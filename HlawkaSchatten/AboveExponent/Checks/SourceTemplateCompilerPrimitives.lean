/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Checks.SourceTemplateDefinitions

/-!
# Source compiler primitive and expression-composition correspondence

Construction only: generic list evaluation and primitive representation lemmas.
The two approved public correspondence targets are not yet declared here.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.SourceTemplate
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval VaryingPowerTrace ArithmeticGraph ArithmeticGraph.Indexed SemanticAuxiliary

theorem source_evalFrom_append (inputs : List ℝ) (left right : List Node)
    (bounds : List RatBounds) (values : List ℝ) :
    evalFrom inputs bounds values (left ++ right) =
      (evalFrom inputs bounds values left).bind
        (fun intermediate => evalFrom inputs (bounds ++ left.map Node.bounds) intermediate right) := by
  induction left generalizing bounds values with
  | nil => simp [evalFrom]
  | cons node rest ih =>
      cases hx : evalNode inputs bounds values node.operation with
      | none => simp [evalFrom, hx]
      | some value => simp [evalFrom, hx, ih, List.append_assoc]

theorem source_evalGraph_append (inputs : List ℝ) (nodes : List Node) (node : Node) :
    evalGraph inputs (nodes ++ [node]) =
      (evalGraph inputs nodes).bind (fun values =>
        (evalNode inputs (nodes.map Node.bounds) values node.operation).map
          (fun value => values ++ [value])) := by
  simp [evalGraph, source_evalFrom_append, evalFrom]
  apply congrArg (fun next : List ℝ → Option (List ℝ) => (evalFrom inputs [] [] nodes).bind next)
  funext values
  cases evalNode inputs (nodes.map Node.bounds) values node.operation <;> rfl

theorem source_realPrimitive_list (data : TemplateData) (inputs values : Array ℝ)
    (operation : Operation) :
    realPrimitive data inputs values operation =
      evalNode inputs.toList data.candidates.toList values.toList operation := by
  cases operation <;> simp only [realPrimitive, evalNode, realReadOne, realReadTwo,
    readOne, readTwo, Array.getElem?_toList]

theorem source_evalNode_bounds_congr (inputs values : List ℝ)
    (left right : List RatBounds) (operation : Operation)
    (hb : ∀ i, i < values.length → left[i]? = right[i]?) :
    evalNode inputs left values operation = evalNode inputs right values operation := by
  cases operation <;> try rfl
  case endpoint i upper =>
    cases hv : values[i]? with
    | none => simp [evalNode, hv]
    | some value =>
        obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp hv
        simp [evalNode, hv, hb i hi]

theorem source_take_succ_of_getElem {α : Type} {values : List α} {n : ℕ} {value : α}
    (h : values[n]? = some value) : values.take (n + 1) = values.take n ++ [value] := by
  induction values generalizing n with
  | nil => simp at h
  | cons first rest ih =>
      cases n with
      | zero =>
          simp at h
          subst value
          rfl
      | succ n =>
          simp only [List.getElem?_cons_succ] at h
          simpa using congrArg (List.cons first) (ih h)

theorem source_state_primitive (data : TemplateData) (inputs : Array ℝ)
    (graph : BuildState) (real : RealState) (h : SourceStateRelation data inputs graph real)
    (operation : Operation) :
    realPrimitive data inputs real.values operation =
      evalNode inputs.toList (graph.nodes.toList.map Node.bounds) real.values.toList operation := by
  rw [source_realPrimitive_list]
  apply source_evalNode_bounds_congr
  intro i hi
  rcases h with ⟨hsize, _, _, _, _, _, hbounds, _⟩
  have hi' : i < graph.nodes.size := by simpa [hsize] using hi
  rw [hbounds, List.getElem?_take_of_lt hi']

theorem source_graphEmit_real {data : TemplateData} {inputs : Array ℝ}
    {graph graph' : BuildState} {real : RealState} {operation : Operation}
    {kind : ValueKind} {result : ValueRef}
    (hstate : SourceStateRelation data inputs graph real)
    (hbuild : graphEmit data operation kind graph = some (result,graph'))
    (hvalue : ∃ value, realPrimitive data inputs real.values operation = some value) :
    ∃ real' : RealState,
      realEmit data inputs operation kind real = some (result,real') ∧
      SourceStateRelation data inputs graph' real' ∧
      graph.nodes.size ≤ graph'.nodes.size ∧ result.node < graph'.nodes.size := by
  obtain ⟨value, hvalue⟩ := hvalue
  have hnode : evalNode inputs.toList (graph.nodes.toList.map Node.bounds)
      real.values.toList operation = some value :=
    (source_state_primitive data inputs graph real hstate operation).symm.trans hvalue
  rcases hstate with ⟨hsize, hsizele, hpower, hpowerle, hnamed, haux, hbounds, heval⟩
  cases hcand : data.candidates[graph.nodes.size]? with
  | none => simp [graphEmit, hcand] at hbuild
  | some candidate =>
      have hp : (ValueRef.mk kind graph.nodes.size,
          { graph with nodes := graph.nodes.push ⟨operation,candidate⟩ }) = (result,graph') := by
        simpa [graphEmit, hcand] using hbuild
      obtain ⟨hr, hg⟩ := Prod.mk.inj hp
      subst result
      subst graph'
      have hindex : graph.nodes.size < data.candidates.size :=
        (Array.getElem?_eq_some_iff.mp hcand).1
      have hcandList : data.candidates.toList[graph.nodes.size]? = some candidate := by
        simpa only [Array.getElem?_toList] using hcand
      refine ⟨{ real with values := real.values.push value }, ?_, ?_, by simp, by simp⟩
      · simp [realEmit, ← hsize, hcand, hvalue]
      · refine ⟨by simpa using congrArg (fun n : ℕ => n + 1) hsize,
          by simpa using hindex, hpower, hpowerle, hnamed, haux, ?_, ?_⟩
        · simpa [Array.toList_push, List.map_append, hbounds] using
            (source_take_succ_of_getElem hcandList).symm
        · rw [Array.toList_push, source_evalGraph_append, heval]
          simp [hnode, Array.toList_push]

theorem source_array_lookup {α : Type} (values : Array α) (i : ℕ)
    (hi : i < values.size) : ∃ value, values[i]? = some value := by
  exact ⟨values[i], by simp [hi]⟩

theorem source_primitive_total {data : TemplateData} {inputs : Array ℝ}
    {graph : BuildState} {real : RealState} (hstate : SourceStateRelation data inputs graph real)
    (operation : Operation) (hcheck : referencesCheck inputs.size graph.nodes.size operation = true) :
    ∃ value, realPrimitive data inputs real.values operation = some value := by
  have hsize := hstate.1
  have hsizele := hstate.2.1
  cases operation with
  | input i =>
      have hi : i < inputs.size := by simpa [referencesCheck, references] using hcheck
      simpa [realPrimitive] using source_array_lookup inputs i hi
  | rational q => exact ⟨(q : ℝ), rfl⟩
  | endpoint i upper =>
      have hi : i < graph.nodes.size := by simpa [referencesCheck, references] using hcheck
      obtain ⟨value, hv⟩ := source_array_lookup real.values i (by simpa [hsize] using hi)
      obtain ⟨candidate, hc⟩ := source_array_lookup data.candidates i (hi.trans_le hsizele)
      exact ⟨((if upper then candidate.hi else candidate.lo : ℚ) : ℝ),
        by simp [realPrimitive, hv, hc]⟩
  | copy i =>
      have hi : i < graph.nodes.size := by simpa [referencesCheck, references] using hcheck
      simpa [realPrimitive] using source_array_lookup real.values i (by simpa [hsize] using hi)
  | add i j =>
      have hij : i < graph.nodes.size ∧ j < graph.nodes.size := by
        simpa [referencesCheck, references] using hcheck
      obtain ⟨a, ha⟩ := source_array_lookup real.values i (by simpa [hsize] using hij.1)
      obtain ⟨b, hb⟩ := source_array_lookup real.values j (by simpa [hsize] using hij.2)
      exact ⟨a + b, by simp [realPrimitive, realReadTwo, ha, hb]⟩
  | sub i j =>
      have hij : i < graph.nodes.size ∧ j < graph.nodes.size := by
        simpa [referencesCheck, references] using hcheck
      obtain ⟨a, ha⟩ := source_array_lookup real.values i (by simpa [hsize] using hij.1)
      obtain ⟨b, hb⟩ := source_array_lookup real.values j (by simpa [hsize] using hij.2)
      exact ⟨a - b, by simp [realPrimitive, realReadTwo, ha, hb]⟩
  | mul i j =>
      have hij : i < graph.nodes.size ∧ j < graph.nodes.size := by
        simpa [referencesCheck, references] using hcheck
      obtain ⟨a, ha⟩ := source_array_lookup real.values i (by simpa [hsize] using hij.1)
      obtain ⟨b, hb⟩ := source_array_lookup real.values j (by simpa [hsize] using hij.2)
      exact ⟨a * b, by simp [realPrimitive, realReadTwo, ha, hb]⟩
  | divide i j =>
      have hij : i < graph.nodes.size ∧ j < graph.nodes.size := by
        simpa [referencesCheck, references] using hcheck
      obtain ⟨a, ha⟩ := source_array_lookup real.values i (by simpa [hsize] using hij.1)
      obtain ⟨b, hb⟩ := source_array_lookup real.values j (by simpa [hsize] using hij.2)
      exact ⟨a / b, by simp [realPrimitive, realReadTwo, ha, hb]⟩
  | realPower i j lower upper =>
      have hij : i < graph.nodes.size ∧ j < graph.nodes.size := by
        simpa [referencesCheck, references] using hcheck
      obtain ⟨a, ha⟩ := source_array_lookup real.values i (by simpa [hsize] using hij.1)
      obtain ⟨b, hb⟩ := source_array_lookup real.values j (by simpa [hsize] using hij.2)
      exact ⟨a ^ b, by simp [realPrimitive, realReadTwo, ha, hb]⟩
  | maximum i j =>
      have hij : i < graph.nodes.size ∧ j < graph.nodes.size := by
        simpa [referencesCheck, references] using hcheck
      obtain ⟨a, ha⟩ := source_array_lookup real.values i (by simpa [hsize] using hij.1)
      obtain ⟨b, hb⟩ := source_array_lookup real.values j (by simpa [hsize] using hij.2)
      exact ⟨max a b, by simp [realPrimitive, realReadTwo, ha, hb]⟩
  | minimum i j =>
      have hij : i < graph.nodes.size ∧ j < graph.nodes.size := by
        simpa [referencesCheck, references] using hcheck
      obtain ⟨a, ha⟩ := source_array_lookup real.values i (by simpa [hsize] using hij.1)
      obtain ⟨b, hb⟩ := source_array_lookup real.values j (by simpa [hsize] using hij.2)
      exact ⟨min a b, by simp [realPrimitive, realReadTwo, ha, hb]⟩
  | negate i =>
      have hi : i < graph.nodes.size := by simpa [referencesCheck, references] using hcheck
      obtain ⟨a, ha⟩ := source_array_lookup real.values i (by simpa [hsize] using hi)
      exact ⟨-a, by simp [realPrimitive, realReadOne, ha]⟩
  | square i =>
      have hi : i < graph.nodes.size := by simpa [referencesCheck, references] using hcheck
      obtain ⟨a, ha⟩ := source_array_lookup real.values i (by simpa [hsize] using hi)
      exact ⟨a ^ (2 : ℕ), by simp [realPrimitive, realReadOne, ha]⟩
  | natPower i n =>
      have hi : i < graph.nodes.size := by simpa [referencesCheck, references] using hcheck
      obtain ⟨a, ha⟩ := source_array_lookup real.values i (by simpa [hsize] using hi)
      exact ⟨a ^ n, by simp [realPrimitive, realReadOne, ha]⟩
  | rootHalf i =>
      have hi : i < graph.nodes.size := by simpa [referencesCheck, references] using hcheck
      obtain ⟨a, ha⟩ := source_array_lookup real.values i (by simpa [hsize] using hi)
      exact ⟨a ^ (1/2 : ℝ), by simp [realPrimitive, realReadOne, ha]⟩

theorem source_graphEmit_checked {data : TemplateData} {inputs : Array ℝ}
    {graph graph' : BuildState} {real : RealState} {operation : Operation}
    {kind : ValueKind} {result : ValueRef}
    (hstate : SourceStateRelation data inputs graph real)
    (hbuild : graphEmit data operation kind graph = some (result,graph'))
    (hcheck : referencesCheck inputs.size graph.nodes.size operation = true) :
    ∃ real' : RealState,
      realEmit data inputs operation kind real = some (result,real') ∧
      SourceStateRelation data inputs graph' real' ∧
      graph.nodes.size ≤ graph'.nodes.size ∧ result.node < graph'.nodes.size := by
  exact source_graphEmit_real hstate hbuild (source_primitive_total hstate operation hcheck)

theorem source_graphCheckedRef_real {data : TemplateData} {inputs : Array ℝ}
    {graph graph' : BuildState} {real : RealState} {v result : ValueRef}
    (hstate : SourceStateRelation data inputs graph real)
    (hbuild : graphCheckedRef v graph = some (result,graph')) :
    ∃ real' : RealState,
      realCheckedRef v real = some (result,real') ∧
      SourceStateRelation data inputs graph' real' ∧
      graph.nodes.size ≤ graph'.nodes.size ∧ result.node < graph'.nodes.size := by
  cases hv : graph.nodes[v.node]? with
  | none => simp [graphCheckedRef, hv] at hbuild
  | some node =>
      have hp : (v,graph) = (result,graph') := by simpa [graphCheckedRef, hv] using hbuild
      obtain ⟨hr, hg⟩ := Prod.mk.inj hp
      subst result
      subst graph'
      have hi : v.node < graph.nodes.size := (Array.getElem?_eq_some_iff.mp hv).1
      obtain ⟨value, hvalue⟩ := source_array_lookup real.values v.node (by simpa [hstate.1] using hi)
      exact ⟨real, by simp [realCheckedRef, hvalue], hstate, Nat.le_refl _, hi⟩

theorem source_graphNamed_real {data : TemplateData} {inputs : Array ℝ}
    {graph graph' : BuildState} {real : RealState} (label : Fin 43) (v : ValueRef)
    (hstate : SourceStateRelation data inputs graph real)
    (hbuild : graphNamed label v graph = some ((),graph')) :
    ∃ real' : RealState,
      realNamed label v real = some ((),real') ∧
      SourceStateRelation data inputs graph' real' ∧ graph.nodes.size = graph'.nodes.size := by
  have hp : ((), { graph with named := graph.named ++ [⟨label,v.node⟩] }) = ((),graph') :=
    Option.some.inj hbuild
  have hg := (Prod.mk.inj hp).2
  subst graph'
  refine ⟨{ real with named := real.named ++ [⟨label,v.node⟩] }, rfl, ?_, rfl⟩
  rcases hstate with ⟨hs, hsl, hp, hpl, hn, ha, hb, he⟩
  exact ⟨hs, hsl, hp, hpl, by simp only [hn], ha, hb, he⟩

theorem source_graphAuxiliary_real {data : TemplateData} {inputs : Array ℝ}
    {graph graph' : BuildState} {real : RealState} (tag : Fin 11) (v : ValueRef)
    (hstate : SourceStateRelation data inputs graph real)
    (hbuild : graphAuxiliary tag v graph = some ((),graph')) :
    ∃ real' : RealState,
      realAuxiliary tag v real = some ((),real') ∧
      SourceStateRelation data inputs graph' real' ∧ graph.nodes.size = graph'.nodes.size := by
  have hp : ((), { graph with auxiliary := graph.auxiliary ++ [⟨tag,v.node⟩] }) = ((),graph') :=
    Option.some.inj hbuild
  have hg := (Prod.mk.inj hp).2
  subst graph'
  refine ⟨{ real with auxiliary := real.auxiliary ++ [⟨tag,v.node⟩] }, rfl, ?_, rfl⟩
  rcases hstate with ⟨hs, hsl, hp, hpl, hn, ha, hb, he⟩
  exact ⟨hs, hsl, hp, hpl, hn, by simp only [ha], hb, he⟩

theorem source_state_bind_some {σ α β : Type} (first : StateT σ Option α)
    (next : α → StateT σ Option β) {before after : σ} {result : β}
    (h : ((do let value ← first; next value) : StateT σ Option β) before = some (result,after)) :
    ∃ value middle, first before = some (value,middle) ∧ next value middle = some (result,after) := by
  change ((first before).bind (fun pair => next pair.1 pair.2)) = some (result,after) at h
  obtain ⟨pair, hf, hn⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨pair.1, pair.2, hf, hn⟩

theorem source_state_bind_of {σ α β : Type} (first : StateT σ Option α)
    (next : α → StateT σ Option β) {before middle after : σ} {value : α} {result : β}
    (hf : first before = some (value,middle)) (hn : next value middle = some (result,after)) :
    ((do let value ← first; next value) : StateT σ Option β) before = some (result,after) := by
  change ((first before).bind (fun pair => next pair.1 pair.2)) = some (result,after)
  exact Option.bind_eq_some_iff.mpr ⟨(value,middle), hf, hn⟩

theorem source_state_pure_some {σ α : Type} (value : α)
    {before after : σ} {result : α}
    (h : (pure value : StateT σ Option α) before = some (result,after)) :
    value = result ∧ before = after := by
  exact Prod.mk.inj (Option.some.inj h)

theorem source_graphEmit_power_preserved {data : TemplateData}
    {graph graph' : BuildState} {operation : Operation} {kind : ValueKind} {result : ValueRef}
    (hbuild : graphEmit data operation kind graph = some (result,graph')) :
    graph'.powerNext = graph.powerNext := by
  cases hcand : data.candidates[graph.nodes.size]? with
  | none => simp [graphEmit, hcand] at hbuild
  | some candidate =>
      have hp : (ValueRef.mk kind graph.nodes.size,
          { graph with nodes := graph.nodes.push ⟨operation,candidate⟩ }) = (result,graph') := by
        simpa [graphEmit, hcand] using hbuild
      exact (congrArg (fun pair : ValueRef × BuildState => pair.2.powerNext) hp).symm

theorem source_graphPower_checked {data : TemplateData} {inputs : Array ℝ}
    {graph graph' : BuildState} {real : RealState} {i j : ℕ} {result : ValueRef}
    (hstate : SourceStateRelation data inputs graph real)
    (hbuild : graphPower data i j graph = some (result,graph'))
    (hi : i < graph.nodes.size) (hj : j < graph.nodes.size) :
    ∃ real' : RealState,
      realPower data inputs i j real = some (result,real') ∧
      SourceStateRelation data inputs graph' real' ∧
      graph.nodes.size ≤ graph'.nodes.size ∧ result.node < graph'.nodes.size := by
  have hpowerBefore := hstate.2.2.1
  cases hw : data.powers[graph.powerNext]? with
  | none => simp [graphPower, hw] at hbuild
  | some witness =>
      cases hemit : graphEmit data (.realPower i j witness.1 witness.2) .interval graph with
      | none => simp [graphPower, hw, hemit] at hbuild
      | some pair =>
          rcases pair with ⟨value,middle⟩
          have hmiddle := source_graphEmit_power_preserved hemit
          have hp : (value, { middle with powerNext := middle.powerNext + 1 }) = (result,graph') := by
            simpa [graphPower, hw, hemit, hmiddle] using hbuild
          obtain ⟨hr, hg⟩ := Prod.mk.inj hp
          subst result
          subst graph'
          have hcheck : referencesCheck inputs.size graph.nodes.size
              (.realPower i j witness.1 witness.2) = true := by
            simp [referencesCheck, references, hi, hj]
          obtain ⟨realMiddle, hrun, hrel, hgrowth, hvalid⟩ :=
            source_graphEmit_checked hstate hemit hcheck
          have hwindex : graph.powerNext < data.powers.size :=
            (Array.getElem?_eq_some_iff.mp hw).1
          refine ⟨{ realMiddle with powerNext := realMiddle.powerNext + 1 }, ?_, ?_, hgrowth, hvalid⟩
          · simp [realPower, ← hpowerBefore, hw, hrun] <;> exact hmiddle.symm.trans hrel.2.2.1
          · rcases hrel with ⟨hs, hsl, hp, hpl, hn, ha, hb, he⟩
            exact ⟨hs, hsl, congrArg (fun n : ℕ => n + 1) hp,
              by simpa [hmiddle] using hwindex, hn, ha, hb, he⟩

def SourceSimulation {α : Type} (data : TemplateData) (inputs : Array ℝ)
    (good : BuildState → α → Prop) (graphAction : Builder α) (realAction : RealBuilder α) : Prop :=
  ∀ (graph : BuildState) (real : RealState) (result : α) (graph' : BuildState),
    SourceStateRelation data inputs graph real → graphAction graph = some (result,graph') →
    ∃ real' : RealState, realAction real = some (result,real') ∧
      SourceStateRelation data inputs graph' real' ∧ graph.nodes.size ≤ graph'.nodes.size ∧ good graph' result

theorem source_argument_mono {before after : ℕ} {argument : Argument}
    (hsize : before ≤ after) (hvalid : argumentInRange before argument) :
    argumentInRange after argument := by
  cases argument with
  | raw q => trivial
  | ref value => exact Nat.lt_of_lt_of_le hvalid hsize

theorem source_pure_sim {α : Type} {data : TemplateData} {inputs : Array ℝ}
    (good : BuildState → α → Prop) (value : α) (hgood : ∀ graph, good graph value) :
    SourceSimulation data inputs good (pure value) (pure value) := by
  intro graph real result graph' hstate hbuild
  obtain ⟨hr, hg⟩ := source_state_pure_some value hbuild
  subst result
  subst graph'
  exact ⟨real, rfl, hstate, Nat.le_refl _, hgood graph⟩

theorem source_failure_sim {α : Type} {data : TemplateData} {inputs : Array ℝ}
    (good : BuildState → α → Prop) :
    SourceSimulation data inputs good (graphBackend data).failure (realBackend data inputs).failure := by
  intro graph real result graph' hstate hbuild
  simp [graphBackend] at hbuild

theorem source_ref_lift {data : TemplateData} {inputs : Array ℝ}
    (graphAction : Builder ValueRef) (realAction : RealBuilder ValueRef)
    (hsim : SourceSimulation data inputs (fun graph v => v.node < graph.nodes.size) graphAction realAction) :
    SourceSimulation data inputs (fun graph a => argumentInRange graph.nodes.size a)
      (do pure (Argument.ref (← graphAction))) (do pure (Argument.ref (← realAction))) := by
  intro graph real result graph' hstate hbuild
  obtain ⟨value,middle,hfirst,hlast⟩ :=
    source_state_bind_some graphAction (fun v => pure (Argument.ref v)) hbuild
  obtain ⟨hr, hg⟩ := source_state_pure_some (Argument.ref value) hlast
  subst result
  subst graph'
  obtain ⟨real',hrun,hrel,hgrowth,hvalid⟩ := hsim graph real value middle hstate hfirst
  refine ⟨real', ?_, hrel, hgrowth, hvalid⟩
  exact source_state_bind_of realAction (fun v => pure (Argument.ref v)) hrun rfl

theorem source_intervalRef_real {data : TemplateData} {inputs : Array ℝ}
    {graph graph' : BuildState} {real : RealState} {v result : ValueRef}
    (hstate : SourceStateRelation data inputs graph real) (hv : v.node < graph.nodes.size)
    (hbuild : intervalRef (graphBackend data) v graph = some (result,graph')) :
    ∃ real' : RealState,
      intervalRef (realBackend data inputs) v real = some (result,real') ∧
      SourceStateRelation data inputs graph' real' ∧
      graph.nodes.size ≤ graph'.nodes.size ∧ result.node < graph'.nodes.size := by
  cases hk : v.kind with
  | interval =>
      have hb : (pure v : Builder ValueRef) graph = some (result,graph') := by
        simpa [intervalRef, hk] using hbuild
      obtain ⟨hr, hg⟩ := source_state_pure_some v hb
      subst result
      subst graph'
      exact ⟨real, by simp [intervalRef, hk] <;> rfl, hstate, Nat.le_refl _, hv⟩
  | scalar =>
      have hb : graphEmit data (.copy v.node) .interval graph = some (result,graph') := by
        simpa [intervalRef, graphBackend, hk] using hbuild
      have hc : referencesCheck inputs.size graph.nodes.size (.copy v.node) = true := by
        simp [referencesCheck, references, hv]
      obtain ⟨real',hrun,hrel,hgrowth,hvalid⟩ := source_graphEmit_checked hstate hb hc
      exact ⟨real', by simpa [intervalRef, realBackend, hk] using hrun, hrel, hgrowth, hvalid⟩

theorem source_emitNumber_real {data : TemplateData} {inputs : Array ℝ}
    {graph graph' : BuildState} {real : RealState} {q : ℚ} {result : ValueRef}
    (hstate : SourceStateRelation data inputs graph real)
    (hbuild : emitNumber (graphBackend data) q graph = some (result,graph')) :
    ∃ real' : RealState,
      emitNumber (realBackend data inputs) q real = some (result,real') ∧
      SourceStateRelation data inputs graph' real' ∧
      graph.nodes.size ≤ graph'.nodes.size ∧ result.node < graph'.nodes.size := by
  have hb : graphEmit data (.rational q) .scalar graph = some (result,graph') := hbuild
  have hc : referencesCheck inputs.size graph.nodes.size (.rational q) = true := by
    simp [referencesCheck, references]
  exact source_graphEmit_checked hstate hb hc

theorem source_sourceRef_real {data : TemplateData} {inputs : Array ℝ}
    {graph graph' : BuildState} {real : RealState} {argument : Argument} {result : ValueRef}
    (hstate : SourceStateRelation data inputs graph real)
    (hvalid : argumentInRange graph.nodes.size argument)
    (hbuild : sourceRef (graphBackend data) argument graph = some (result,graph')) :
    ∃ real' : RealState,
      sourceRef (realBackend data inputs) argument real = some (result,real') ∧
      SourceStateRelation data inputs graph' real' ∧
      graph.nodes.size ≤ graph'.nodes.size ∧ result.node < graph'.nodes.size := by
  cases argument with
  | raw q => simp [sourceRef, graphBackend] at hbuild
  | ref v =>
      have hb : (pure v : Builder ValueRef) graph = some (result,graph') := hbuild
      obtain ⟨hr, hg⟩ := source_state_pure_some v hb
      subst result
      subst graph'
      exact ⟨real, rfl, hstate, Nat.le_refl _, hvalid⟩

theorem source_requireInterval_real {data : TemplateData} {inputs : Array ℝ}
    {graph graph' : BuildState} {real : RealState} {v result : ValueRef}
    (hstate : SourceStateRelation data inputs graph real) (hv : v.node < graph.nodes.size)
    (hbuild : requireInterval (graphBackend data) v graph = some (result,graph')) :
    ∃ real' : RealState,
      requireInterval (realBackend data inputs) v real = some (result,real') ∧
      SourceStateRelation data inputs graph' real' ∧
      graph.nodes.size ≤ graph'.nodes.size ∧ result.node < graph'.nodes.size := by
  by_cases hk : v.kind = .interval
  · have hb : (pure v : Builder ValueRef) graph = some (result,graph') := by
      simpa [requireInterval, hk] using hbuild
    obtain ⟨hr, hg⟩ := source_state_pure_some v hb
    subst result
    subst graph'
    exact ⟨real, by simp [requireInterval, hk] <;> rfl, hstate, Nat.le_refl _, hv⟩
  · simp [requireInterval, hk, graphBackend] at hbuild

theorem source_requireScalar_real {data : TemplateData} {inputs : Array ℝ}
    {graph graph' : BuildState} {real : RealState} {v result : ValueRef}
    (hstate : SourceStateRelation data inputs graph real) (hv : v.node < graph.nodes.size)
    (hbuild : requireScalar (graphBackend data) v graph = some (result,graph')) :
    ∃ real' : RealState,
      requireScalar (realBackend data inputs) v real = some (result,real') ∧
      SourceStateRelation data inputs graph' real' ∧
      graph.nodes.size ≤ graph'.nodes.size ∧ result.node < graph'.nodes.size := by
  by_cases hk : v.kind = .scalar
  · have hb : (pure v : Builder ValueRef) graph = some (result,graph') := by
      simpa [requireScalar, hk] using hbuild
    obtain ⟨hr, hg⟩ := source_state_pure_some v hb
    subst result
    subst graph'
    exact ⟨real, by simp [requireScalar, hk] <;> rfl, hstate, Nat.le_refl _, hv⟩
  · simp [requireScalar, hk, graphBackend] at hbuild

theorem source_intervalPair_real {data : TemplateData} {inputs : Array ℝ}
    {graph graph' : BuildState} {real : RealState} {a b : ValueRef} {result : ValueRef × ValueRef}
    (hstate : SourceStateRelation data inputs graph real)
    (haValid : a.node < graph.nodes.size) (hbValid : b.node < graph.nodes.size)
    (hbuild : intervalPair (graphBackend data) a b graph = some (result,graph')) :
    ∃ real' : RealState,
      intervalPair (realBackend data inputs) a b real = some (result,real') ∧
      SourceStateRelation data inputs graph' real' ∧ graph.nodes.size ≤ graph'.nodes.size ∧
      result.1.node < graph'.nodes.size ∧ result.2.node < graph'.nodes.size := by
  obtain ⟨a',middleA,ha,htail⟩ := source_state_bind_some
    (intervalRef (graphBackend data) a)
    (fun a' => do let b' ← intervalRef (graphBackend data) b; pure (a',b')) hbuild
  obtain ⟨b',middleB,hb,hfinish⟩ := source_state_bind_some
    (intervalRef (graphBackend data) b) (fun b' => pure (a',b')) htail
  obtain ⟨hr, hg⟩ := source_state_pure_some (a',b') hfinish
  subst result
  subst graph'
  obtain ⟨realA,hra,hrelA,hgrowthA,hgoodA⟩ := source_intervalRef_real hstate haValid ha
  have hbValid' : b.node < middleA.nodes.size := Nat.lt_of_lt_of_le hbValid hgrowthA
  obtain ⟨realB,hrb,hrelB,hgrowthB,hgoodB⟩ := source_intervalRef_real hrelA hbValid' hb
  refine ⟨realB, ?_, hrelB, Nat.le_trans hgrowthA hgrowthB,
    Nat.lt_of_lt_of_le hgoodA hgrowthB, hgoodB⟩
  apply source_state_bind_of (intervalRef (realBackend data inputs) a)
    (fun a' => do let b' ← intervalRef (realBackend data inputs) b; pure (a',b')) hra
  exact source_state_bind_of (intervalRef (realBackend data inputs) b) (fun b' => pure (a',b')) hrb rfl

theorem source_argumentInterval_real {data : TemplateData} {inputs : Array ℝ}
    {graph graph' : BuildState} {real : RealState} {argument : Argument} {result : ValueRef}
    (hstate : SourceStateRelation data inputs graph real)
    (hvalid : argumentInRange graph.nodes.size argument)
    (hbuild : argumentInterval (graphBackend data) argument graph = some (result,graph')) :
    ∃ real' : RealState,
      argumentInterval (realBackend data inputs) argument real = some (result,real') ∧
      SourceStateRelation data inputs graph' real' ∧
      graph.nodes.size ≤ graph'.nodes.size ∧ result.node < graph'.nodes.size := by
  cases argument with
  | ref v => exact source_intervalRef_real hstate hvalid hbuild
  | raw q =>
      obtain ⟨number,middle,hnumber,hinterval⟩ := source_state_bind_some
        (emitNumber (graphBackend data) q) (intervalRef (graphBackend data)) hbuild
      obtain ⟨realMiddle,hrnumber,hrel,hgrowth,hgood⟩ := source_emitNumber_real hstate hnumber
      obtain ⟨real',hrinterval,hrel',hgrowth',hgood'⟩ := source_intervalRef_real hrel hgood hinterval
      refine ⟨real', ?_, hrel', Nat.le_trans hgrowth hgrowth', hgood'⟩
      exact source_state_bind_of (emitNumber (realBackend data inputs) q)
        (intervalRef (realBackend data inputs)) hrnumber hrinterval

theorem source_coerceForReceiver_real {data : TemplateData} {inputs : Array ℝ}
    {graph graph' : BuildState} {real : RealState} (receiver : ValueRef)
    {argument : Argument} {result : ValueRef}
    (hstate : SourceStateRelation data inputs graph real)
    (hvalid : argumentInRange graph.nodes.size argument)
    (hbuild : coerceForReceiver (graphBackend data) receiver argument graph = some (result,graph')) :
    ∃ real' : RealState,
      coerceForReceiver (realBackend data inputs) receiver argument real = some (result,real') ∧
      SourceStateRelation data inputs graph' real' ∧
      graph.nodes.size ≤ graph'.nodes.size ∧ result.node < graph'.nodes.size := by
  cases hk : receiver.kind with
  | interval =>
      have hb : argumentInterval (graphBackend data) argument graph = some (result,graph') := by
        simpa [coerceForReceiver, hk] using hbuild
      obtain ⟨real',hrun,hrel,hgrowth,hgood⟩ := source_argumentInterval_real hstate hvalid hb
      exact ⟨real', by simpa [coerceForReceiver, hk] using hrun, hrel, hgrowth, hgood⟩
  | scalar =>
      cases argument with
      | raw q =>
          have hb : emitNumber (graphBackend data) q graph = some (result,graph') := by
            simpa [coerceForReceiver, hk] using hbuild
          obtain ⟨real',hrun,hrel,hgrowth,hgood⟩ := source_emitNumber_real hstate hb
          exact ⟨real', by simpa [coerceForReceiver, hk] using hrun, hrel, hgrowth, hgood⟩
      | ref v =>
          have hb : requireScalar (graphBackend data) v graph = some (result,graph') := by
            simpa [coerceForReceiver, hk] using hbuild
          obtain ⟨real',hrun,hrel,hgrowth,hgood⟩ := source_requireScalar_real hstate hvalid hb
          exact ⟨real', by simpa [coerceForReceiver, hk] using hrun, hrel, hgrowth, hgood⟩

def sourceSimpleBinary {M : Type → Type} [Monad M] (backend : Backend M)
    (operation : ℕ → ℕ → Operation) (a b : ValueRef) : M ValueRef := do
  if a.kind = .scalar ∧ b.kind = .scalar then
    backend.emit (operation a.node b.node) .scalar
  else
    let pair ← intervalPair backend a b
    backend.emit (operation pair.1.node pair.2.node) .interval

theorem source_simpleBinary_real {data : TemplateData} {inputs : Array ℝ}
    {graph graph' : BuildState} {real : RealState} (operation : ℕ → ℕ → Operation)
    (hoperation : ∀ n k i j, i < k → j < k → referencesCheck n k (operation i j) = true)
    {a b result : ValueRef} (hstate : SourceStateRelation data inputs graph real)
    (ha : a.node < graph.nodes.size) (hb : b.node < graph.nodes.size)
    (hbuild : sourceSimpleBinary (graphBackend data) operation a b graph = some (result,graph')) :
    ∃ real' : RealState,
      sourceSimpleBinary (realBackend data inputs) operation a b real = some (result,real') ∧
      SourceStateRelation data inputs graph' real' ∧
      graph.nodes.size ≤ graph'.nodes.size ∧ result.node < graph'.nodes.size := by
  by_cases hk : a.kind = .scalar ∧ b.kind = .scalar
  · have hbuild' : graphEmit data (operation a.node b.node) .scalar graph = some (result,graph') := by
      simpa [sourceSimpleBinary, graphBackend, hk] using hbuild
    obtain ⟨real',hrun,hrel,hgrowth,hvalid⟩ := source_graphEmit_checked hstate hbuild'
      (hoperation inputs.size graph.nodes.size a.node b.node ha hb)
    exact ⟨real', by simpa [sourceSimpleBinary, realBackend, hk] using hrun, hrel, hgrowth, hvalid⟩
  · have hbuild' :
        ((do let pair ← intervalPair (graphBackend data) a b
             (graphBackend data).emit (operation pair.1.node pair.2.node) .interval) : Builder ValueRef)
          graph = some (result,graph') := by
      simpa [sourceSimpleBinary, hk] using hbuild
    obtain ⟨pair,middle,hpair,hemit⟩ := source_state_bind_some
      (intervalPair (graphBackend data) a b)
      (fun pair => (graphBackend data).emit (operation pair.1.node pair.2.node) .interval) hbuild'
    obtain ⟨realMiddle,hrpair,hrel,hgrowth,hgoodA,hgoodB⟩ := source_intervalPair_real hstate ha hb hpair
    obtain ⟨real',hremit,hrel',hgrowth',hgood⟩ := source_graphEmit_checked hrel hemit
      (hoperation inputs.size middle.nodes.size pair.1.node pair.2.node hgoodA hgoodB)
    refine ⟨real', ?_, hrel', Nat.le_trans hgrowth hgrowth', hgood⟩
    have hrun := source_state_bind_of (intervalPair (realBackend data inputs) a b)
      (fun pair => (realBackend data inputs).emit (operation pair.1.node pair.2.node) .interval) hrpair hremit
    simpa [sourceSimpleBinary, hk] using hrun

theorem source_emitAdd_real {data : TemplateData} {inputs : Array ℝ}
    {graph graph' : BuildState} {real : RealState} {a b result : ValueRef}
    (hstate : SourceStateRelation data inputs graph real)
    (ha : a.node < graph.nodes.size) (hb : b.node < graph.nodes.size)
    (hbuild : emitAdd (graphBackend data) a b graph = some (result,graph')) :
    ∃ real' : RealState,
      emitAdd (realBackend data inputs) a b real = some (result,real') ∧
      SourceStateRelation data inputs graph' real' ∧
      graph.nodes.size ≤ graph'.nodes.size ∧ result.node < graph'.nodes.size := by
  have hbuild' : sourceSimpleBinary (graphBackend data) .add a b graph = some (result,graph') := by
    simpa [sourceSimpleBinary, emitAdd] using hbuild
  have hc : ∀ n k i j, i < k → j < k → referencesCheck n k (.add i j) = true := by
    intro n k i j hi hj
    simp [referencesCheck, references, hi, hj]
  obtain ⟨real',hrun,hrel,hgrowth,hgood⟩ := source_simpleBinary_real .add hc hstate ha hb hbuild'
  exact ⟨real', by simpa [sourceSimpleBinary, emitAdd] using hrun, hrel, hgrowth, hgood⟩

theorem source_emitMul_real {data : TemplateData} {inputs : Array ℝ}
    {graph graph' : BuildState} {real : RealState} {a b result : ValueRef}
    (hstate : SourceStateRelation data inputs graph real)
    (ha : a.node < graph.nodes.size) (hb : b.node < graph.nodes.size)
    (hbuild : emitMul (graphBackend data) a b graph = some (result,graph')) :
    ∃ real' : RealState,
      emitMul (realBackend data inputs) a b real = some (result,real') ∧
      SourceStateRelation data inputs graph' real' ∧
      graph.nodes.size ≤ graph'.nodes.size ∧ result.node < graph'.nodes.size := by
  have hbuild' : sourceSimpleBinary (graphBackend data) .mul a b graph = some (result,graph') := by
    simpa [sourceSimpleBinary, emitMul] using hbuild
  have hc : ∀ n k i j, i < k → j < k → referencesCheck n k (.mul i j) = true := by
    intro n k i j hi hj
    simp [referencesCheck, references, hi, hj]
  obtain ⟨real',hrun,hrel,hgrowth,hgood⟩ := source_simpleBinary_real .mul hc hstate ha hb hbuild'
  exact ⟨real', by simpa [sourceSimpleBinary, emitMul] using hrun, hrel, hgrowth, hgood⟩

theorem source_emitMaximum_real {data : TemplateData} {inputs : Array ℝ}
    {graph graph' : BuildState} {real : RealState} {a b result : ValueRef}
    (hstate : SourceStateRelation data inputs graph real)
    (ha : a.node < graph.nodes.size) (hb : b.node < graph.nodes.size)
    (hbuild : emitMaximum (graphBackend data) a b graph = some (result,graph')) :
    ∃ real' : RealState,
      emitMaximum (realBackend data inputs) a b real = some (result,real') ∧
      SourceStateRelation data inputs graph' real' ∧
      graph.nodes.size ≤ graph'.nodes.size ∧ result.node < graph'.nodes.size := by
  have hbuild' : sourceSimpleBinary (graphBackend data) .maximum a b graph = some (result,graph') := by
    simpa [sourceSimpleBinary, emitMaximum] using hbuild
  have hc : ∀ n k i j, i < k → j < k → referencesCheck n k (.maximum i j) = true := by
    intro n k i j hi hj
    simp [referencesCheck, references, hi, hj]
  obtain ⟨real',hrun,hrel,hgrowth,hgood⟩ := source_simpleBinary_real .maximum hc hstate ha hb hbuild'
  exact ⟨real', by simpa [sourceSimpleBinary, emitMaximum] using hrun, hrel, hgrowth, hgood⟩

theorem source_emitMinimum_real {data : TemplateData} {inputs : Array ℝ}
    {graph graph' : BuildState} {real : RealState} {a b result : ValueRef}
    (hstate : SourceStateRelation data inputs graph real)
    (ha : a.node < graph.nodes.size) (hb : b.node < graph.nodes.size)
    (hbuild : emitMinimum (graphBackend data) a b graph = some (result,graph')) :
    ∃ real' : RealState,
      emitMinimum (realBackend data inputs) a b real = some (result,real') ∧
      SourceStateRelation data inputs graph' real' ∧
      graph.nodes.size ≤ graph'.nodes.size ∧ result.node < graph'.nodes.size := by
  have hbuild' : sourceSimpleBinary (graphBackend data) .minimum a b graph = some (result,graph') := by
    simpa [sourceSimpleBinary, emitMinimum] using hbuild
  have hc : ∀ n k i j, i < k → j < k → referencesCheck n k (.minimum i j) = true := by
    intro n k i j hi hj
    simp [referencesCheck, references, hi, hj]
  obtain ⟨real',hrun,hrel,hgrowth,hgood⟩ := source_simpleBinary_real .minimum hc hstate ha hb hbuild'
  exact ⟨real', by simpa [sourceSimpleBinary, emitMinimum] using hrun, hrel, hgrowth, hgood⟩

theorem source_emitPositiveInverse_real {data : TemplateData} {inputs : Array ℝ}
    {graph graph' : BuildState} {real : RealState} {v result : ValueRef}
    (hstate : SourceStateRelation data inputs graph real) (hv : v.node < graph.nodes.size)
    (hbuild : emitPositiveInverse (graphBackend data) v graph = some (result,graph')) :
    ∃ real' : RealState,
      emitPositiveInverse (realBackend data inputs) v real = some (result,real') ∧
      SourceStateRelation data inputs graph' real' ∧
      graph.nodes.size ≤ graph'.nodes.size ∧ result.node < graph'.nodes.size := by
  obtain ⟨one,middleA,hnumber,htail⟩ := source_state_bind_some
    (emitNumber (graphBackend data) 1)
    (fun one => do let one' ← intervalRef (graphBackend data) one
                   (graphBackend data).emit (.divide one'.node v.node) .interval) hbuild
  obtain ⟨one',middleB,hinterval,hemit⟩ := source_state_bind_some
    (intervalRef (graphBackend data) one)
    (fun one' => (graphBackend data).emit (.divide one'.node v.node) .interval) htail
  obtain ⟨realA,hrnumber,hrelA,hgrowthA,hgoodA⟩ := source_emitNumber_real hstate hnumber
  obtain ⟨realB,hrinterval,hrelB,hgrowthB,hgoodB⟩ := source_intervalRef_real hrelA hgoodA hinterval
  have hvB : v.node < middleB.nodes.size := Nat.lt_of_lt_of_le hv (Nat.le_trans hgrowthA hgrowthB)
  have hc : referencesCheck inputs.size middleB.nodes.size (.divide one'.node v.node) = true := by
    simp [referencesCheck, references, hgoodB, hvB]
  obtain ⟨real',hremit,hrel',hgrowth',hgood⟩ := source_graphEmit_checked hrelB hemit hc
  refine ⟨real', ?_, hrel', Nat.le_trans (Nat.le_trans hgrowthA hgrowthB) hgrowth', hgood⟩
  apply source_state_bind_of (emitNumber (realBackend data inputs) 1)
    (fun one => do let one' ← intervalRef (realBackend data inputs) one
                   (realBackend data inputs).emit (.divide one'.node v.node) .interval) hrnumber
  exact source_state_bind_of (intervalRef (realBackend data inputs) one)
    (fun one' => (realBackend data inputs).emit (.divide one'.node v.node) .interval) hrinterval hremit

theorem source_emitSub_real {data : TemplateData} {inputs : Array ℝ}
    {graph graph' : BuildState} {real : RealState} {a b result : ValueRef}
    (hstate : SourceStateRelation data inputs graph real)
    (ha : a.node < graph.nodes.size) (hb : b.node < graph.nodes.size)
    (hbuild : emitSub (graphBackend data) a b graph = some (result,graph')) :
    ∃ real' : RealState,
      emitSub (realBackend data inputs) a b real = some (result,real') ∧
      SourceStateRelation data inputs graph' real' ∧
      graph.nodes.size ≤ graph'.nodes.size ∧ result.node < graph'.nodes.size := by
  by_cases hk : a.kind = .scalar ∧ b.kind = .scalar
  · have hbuild' : graphEmit data (.sub a.node b.node) .scalar graph = some (result,graph') := by
      simpa [emitSub, graphBackend, hk] using hbuild
    have hc : referencesCheck inputs.size graph.nodes.size (.sub a.node b.node) = true := by
      simp [referencesCheck, references, ha, hb]
    obtain ⟨real',hrun,hrel,hgrowth,hgood⟩ := source_graphEmit_checked hstate hbuild' hc
    exact ⟨real', by simpa [emitSub, realBackend, hk] using hrun, hrel, hgrowth, hgood⟩
  · have hbuild' :
        ((do let pair ← intervalPair (graphBackend data) a b
             let minus ← (graphBackend data).emit (.negate pair.2.node) .interval
             (graphBackend data).emit (.add pair.1.node minus.node) .interval) : Builder ValueRef)
          graph = some (result,graph') := by
      simpa [emitSub, hk] using hbuild
    obtain ⟨pair,middleA,hpair,htail⟩ := source_state_bind_some
      (intervalPair (graphBackend data) a b)
      (fun pair => do let minus ← (graphBackend data).emit (.negate pair.2.node) .interval
                      (graphBackend data).emit (.add pair.1.node minus.node) .interval) hbuild'
    obtain ⟨minus,middleB,hmid,hfinal⟩ := source_state_bind_some
      ((graphBackend data).emit (.negate pair.2.node) .interval)
      (fun minus => (graphBackend data).emit (.add pair.1.node minus.node) .interval) htail
    obtain ⟨realA,hrpair,hrelA,hgrowthA,hgoodA,hgoodB⟩ := source_intervalPair_real hstate ha hb hpair
    have hcMid : referencesCheck inputs.size middleA.nodes.size (.negate pair.2.node) = true := by
      simp [referencesCheck, references, hgoodB]
    obtain ⟨realB,hrmid,hrelB,hgrowthB,hgoodMid⟩ := source_graphEmit_checked hrelA hmid hcMid
    have hgoodA' : pair.1.node < middleB.nodes.size := Nat.lt_of_lt_of_le hgoodA hgrowthB
    have hcFinal : referencesCheck inputs.size middleB.nodes.size (.add pair.1.node minus.node) = true := by
      simp [referencesCheck, references, hgoodA', hgoodMid]
    obtain ⟨real',hrfinal,hrel',hgrowth',hgood⟩ := source_graphEmit_checked hrelB hfinal hcFinal
    refine ⟨real', ?_, hrel', Nat.le_trans (Nat.le_trans hgrowthA hgrowthB) hgrowth', hgood⟩
    have hrun := source_state_bind_of (intervalPair (realBackend data inputs) a b)
      (fun pair => do let minus ← (realBackend data inputs).emit (.negate pair.2.node) .interval
                      (realBackend data inputs).emit (.add pair.1.node minus.node) .interval) hrpair
      (source_state_bind_of ((realBackend data inputs).emit (.negate pair.2.node) .interval)
        (fun minus => (realBackend data inputs).emit (.add pair.1.node minus.node) .interval) hrmid hrfinal)
    simpa [emitSub, hk] using hrun

theorem source_emitDivide_real {data : TemplateData} {inputs : Array ℝ}
    {graph graph' : BuildState} {real : RealState} {a b result : ValueRef}
    (hstate : SourceStateRelation data inputs graph real)
    (ha : a.node < graph.nodes.size) (hb : b.node < graph.nodes.size)
    (hbuild : emitDivide (graphBackend data) a b graph = some (result,graph')) :
    ∃ real' : RealState,
      emitDivide (realBackend data inputs) a b real = some (result,real') ∧
      SourceStateRelation data inputs graph' real' ∧
      graph.nodes.size ≤ graph'.nodes.size ∧ result.node < graph'.nodes.size := by
  by_cases hk : a.kind = .scalar ∧ b.kind = .scalar
  · have hbuild' : graphEmit data (.divide a.node b.node) .scalar graph = some (result,graph') := by
      simpa [emitDivide, graphBackend, hk] using hbuild
    have hc : referencesCheck inputs.size graph.nodes.size (.divide a.node b.node) = true := by
      simp [referencesCheck, references, ha, hb]
    obtain ⟨real',hrun,hrel,hgrowth,hgood⟩ := source_graphEmit_checked hstate hbuild' hc
    exact ⟨real', by simpa [emitDivide, realBackend, hk] using hrun, hrel, hgrowth, hgood⟩
  · have hbuild' :
        ((do let pair ← intervalPair (graphBackend data) a b
             let inverse ← emitPositiveInverse (graphBackend data) pair.2
             (graphBackend data).emit (.mul pair.1.node inverse.node) .interval) : Builder ValueRef)
          graph = some (result,graph') := by
      simpa [emitDivide, hk] using hbuild
    obtain ⟨pair,middleA,hpair,htail⟩ := source_state_bind_some
      (intervalPair (graphBackend data) a b)
      (fun pair => do let inverse ← emitPositiveInverse (graphBackend data) pair.2
                      (graphBackend data).emit (.mul pair.1.node inverse.node) .interval) hbuild'
    obtain ⟨inverse,middleB,hmid,hfinal⟩ := source_state_bind_some
      (emitPositiveInverse (graphBackend data) pair.2)
      (fun inverse => (graphBackend data).emit (.mul pair.1.node inverse.node) .interval) htail
    obtain ⟨realA,hrpair,hrelA,hgrowthA,hgoodA,hgoodB⟩ := source_intervalPair_real hstate ha hb hpair
    obtain ⟨realB,hrmid,hrelB,hgrowthB,hgoodMid⟩ := source_emitPositiveInverse_real hrelA hgoodB hmid
    have hgoodA' : pair.1.node < middleB.nodes.size := Nat.lt_of_lt_of_le hgoodA hgrowthB
    have hcFinal : referencesCheck inputs.size middleB.nodes.size (.mul pair.1.node inverse.node) = true := by
      simp [referencesCheck, references, hgoodA', hgoodMid]
    obtain ⟨real',hrfinal,hrel',hgrowth',hgood⟩ := source_graphEmit_checked hrelB hfinal hcFinal
    refine ⟨real', ?_, hrel', Nat.le_trans (Nat.le_trans hgrowthA hgrowthB) hgrowth', hgood⟩
    have hrun := source_state_bind_of (intervalPair (realBackend data inputs) a b)
      (fun pair => do let inverse ← emitPositiveInverse (realBackend data inputs) pair.2
                      (realBackend data inputs).emit (.mul pair.1.node inverse.node) .interval) hrpair
      (source_state_bind_of (emitPositiveInverse (realBackend data inputs) pair.2)
        (fun inverse => (realBackend data inputs).emit (.mul pair.1.node inverse.node) .interval) hrmid hrfinal)
    simpa [emitDivide, hk] using hrun

theorem source_emitPower_real {data : TemplateData} {inputs : Array ℝ}
    {graph graph' : BuildState} {real : RealState} {a b result : ValueRef}
    (hstate : SourceStateRelation data inputs graph real)
    (ha : a.node < graph.nodes.size) (hb : b.node < graph.nodes.size)
    (hbuild : emitPower (graphBackend data) a b graph = some (result,graph')) :
    ∃ real' : RealState,
      emitPower (realBackend data inputs) a b real = some (result,real') ∧
      SourceStateRelation data inputs graph' real' ∧
      graph.nodes.size ≤ graph'.nodes.size ∧ result.node < graph'.nodes.size := by
  exact source_graphPower_checked hstate hbuild ha hb

def SourceBinarySimulation (data : TemplateData) (inputs : Array ℝ)
    (operationGraph : Backend Builder → ValueRef → ValueRef → Builder ValueRef)
    (operationReal : Backend RealBuilder → ValueRef → ValueRef → RealBuilder ValueRef) : Prop :=
  ∀ (graph : BuildState) (real : RealState) (a b result : ValueRef) (graph' : BuildState),
    SourceStateRelation data inputs graph real → a.node < graph.nodes.size → b.node < graph.nodes.size →
    operationGraph (graphBackend data) a b graph = some (result,graph') →
    ∃ real' : RealState,
      operationReal (realBackend data inputs) a b real = some (result,real') ∧
      SourceStateRelation data inputs graph' real' ∧
      graph.nodes.size ≤ graph'.nodes.size ∧ result.node < graph'.nodes.size

theorem source_applyBinary_real {data : TemplateData} {inputs : Array ℝ}
    (operationGraph : Backend Builder → ValueRef → ValueRef → Builder ValueRef)
    (operationReal : Backend RealBuilder → ValueRef → ValueRef → RealBuilder ValueRef)
    (hsim : SourceBinarySimulation data inputs operationGraph operationReal)
    {graph graph' : BuildState} {real : RealState} (reverseRawLeft : Bool)
    {a b : Argument} {result : ValueRef} (hstate : SourceStateRelation data inputs graph real)
    (ha : argumentInRange graph.nodes.size a) (hb : argumentInRange graph.nodes.size b)
    (hbuild : applyBinary (graphBackend data) operationGraph reverseRawLeft a b graph = some (result,graph')) :
    ∃ real' : RealState,
      applyBinary (realBackend data inputs) operationReal reverseRawLeft a b real = some (result,real') ∧
      SourceStateRelation data inputs graph' real' ∧
      graph.nodes.size ≤ graph'.nodes.size ∧ result.node < graph'.nodes.size := by
  cases a with
  | raw q =>
      cases b with
      | raw r => simp [applyBinary, graphBackend] at hbuild
      | ref v =>
          cases hreverse : reverseRawLeft with
          | false =>
              have hbuild' :
                  ((do let number ← coerceForReceiver (graphBackend data) v (.raw q)
                       operationGraph (graphBackend data) number v) : Builder ValueRef)
                    graph = some (result,graph') := by
                simpa [applyBinary, hreverse] using hbuild
              obtain ⟨number,middle,hcoerce,hop⟩ := source_state_bind_some
                (coerceForReceiver (graphBackend data) v (.raw q))
                (fun number => operationGraph (graphBackend data) number v) hbuild'
              obtain ⟨realMiddle,hrcoerce,hrel,hgrowth,hgood⟩ :=
                source_coerceForReceiver_real v hstate (by trivial) hcoerce
              have hv : v.node < middle.nodes.size := Nat.lt_of_lt_of_le hb hgrowth
              obtain ⟨real',hrop,hrel',hgrowth',hgood'⟩ :=
                hsim middle realMiddle number v result graph' hrel hgood hv hop
              refine ⟨real', ?_, hrel', Nat.le_trans hgrowth hgrowth', hgood'⟩
              have hrun := source_state_bind_of (coerceForReceiver (realBackend data inputs) v (.raw q))
                (fun number => operationReal (realBackend data inputs) number v) hrcoerce hrop
              simpa [applyBinary, hreverse] using hrun
          | true =>
              have hbuild' :
                  ((do let number ← coerceForReceiver (graphBackend data) v (.raw q)
                       operationGraph (graphBackend data) v number) : Builder ValueRef)
                    graph = some (result,graph') := by
                simpa [applyBinary, hreverse] using hbuild
              obtain ⟨number,middle,hcoerce,hop⟩ := source_state_bind_some
                (coerceForReceiver (graphBackend data) v (.raw q))
                (fun number => operationGraph (graphBackend data) v number) hbuild'
              obtain ⟨realMiddle,hrcoerce,hrel,hgrowth,hgood⟩ :=
                source_coerceForReceiver_real v hstate (by trivial) hcoerce
              have hv : v.node < middle.nodes.size := Nat.lt_of_lt_of_le hb hgrowth
              obtain ⟨real',hrop,hrel',hgrowth',hgood'⟩ :=
                hsim middle realMiddle v number result graph' hrel hv hgood hop
              refine ⟨real', ?_, hrel', Nat.le_trans hgrowth hgrowth', hgood'⟩
              have hrun := source_state_bind_of (coerceForReceiver (realBackend data inputs) v (.raw q))
                (fun number => operationReal (realBackend data inputs) v number) hrcoerce hrop
              simpa [applyBinary, hreverse] using hrun
  | ref v =>
      cases b with
      | raw q =>
          have hbuild' :
              ((do let number ← coerceForReceiver (graphBackend data) v (.raw q)
                   operationGraph (graphBackend data) v number) : Builder ValueRef)
                graph = some (result,graph') := by
            simpa [applyBinary] using hbuild
          obtain ⟨number,middle,hcoerce,hop⟩ := source_state_bind_some
            (coerceForReceiver (graphBackend data) v (.raw q))
            (fun number => operationGraph (graphBackend data) v number) hbuild'
          obtain ⟨realMiddle,hrcoerce,hrel,hgrowth,hgood⟩ :=
            source_coerceForReceiver_real v hstate (by trivial) hcoerce
          have hv : v.node < middle.nodes.size := Nat.lt_of_lt_of_le ha hgrowth
          obtain ⟨real',hrop,hrel',hgrowth',hgood'⟩ :=
            hsim middle realMiddle v number result graph' hrel hv hgood hop
          refine ⟨real', ?_, hrel', Nat.le_trans hgrowth hgrowth', hgood'⟩
          have hrun := source_state_bind_of (coerceForReceiver (realBackend data inputs) v (.raw q))
            (fun number => operationReal (realBackend data inputs) v number) hrcoerce hrop
          simpa [applyBinary] using hrun
      | ref w =>
          have hbuild' : operationGraph (graphBackend data) v w graph = some (result,graph') := by
            simpa [applyBinary] using hbuild
          obtain ⟨real',hrun,hrel,hgrowth,hgood⟩ := hsim graph real v w result graph' hstate ha hb hbuild'
          exact ⟨real', by simpa [applyBinary] using hrun, hrel, hgrowth, hgood⟩

theorem source_applyMethod_real {data : TemplateData} {inputs : Array ℝ}
    (operationGraph : Backend Builder → ValueRef → ValueRef → Builder ValueRef)
    (operationReal : Backend RealBuilder → ValueRef → ValueRef → RealBuilder ValueRef)
    (hsim : SourceBinarySimulation data inputs operationGraph operationReal)
    {graph graph' : BuildState} {real : RealState} {a b : Argument} {result : ValueRef}
    (hstate : SourceStateRelation data inputs graph real)
    (ha : argumentInRange graph.nodes.size a) (hb : argumentInRange graph.nodes.size b)
    (hbuild : applyMethod (graphBackend data) operationGraph a b graph = some (result,graph')) :
    ∃ real' : RealState,
      applyMethod (realBackend data inputs) operationReal a b real = some (result,real') ∧
      SourceStateRelation data inputs graph' real' ∧
      graph.nodes.size ≤ graph'.nodes.size ∧ result.node < graph'.nodes.size := by
  cases a with
  | raw q => simp [applyMethod, graphBackend] at hbuild
  | ref v =>
      have hbuild' :
          ((do let other ← coerceForReceiver (graphBackend data) v b
               operationGraph (graphBackend data) v other) : Builder ValueRef)
            graph = some (result,graph') := by
        simpa [applyMethod] using hbuild
      obtain ⟨other,middle,hcoerce,hop⟩ := source_state_bind_some
        (coerceForReceiver (graphBackend data) v b)
        (fun other => operationGraph (graphBackend data) v other) hbuild'
      obtain ⟨realMiddle,hrcoerce,hrel,hgrowth,hgood⟩ := source_coerceForReceiver_real v hstate hb hcoerce
      have hv : v.node < middle.nodes.size := Nat.lt_of_lt_of_le ha hgrowth
      obtain ⟨real',hrop,hrel',hgrowth',hgood'⟩ := hsim middle realMiddle v other result graph' hrel hv hgood hop
      refine ⟨real', ?_, hrel', Nat.le_trans hgrowth hgrowth', hgood'⟩
      have hrun := source_state_bind_of (coerceForReceiver (realBackend data inputs) v b)
        (fun other => operationReal (realBackend data inputs) v other) hrcoerce hrop
      simpa [applyMethod] using hrun

theorem source_compile_unary_real {data : TemplateData} {inputs : Array ℝ}
    (expression : SourceExpr)
    (hcompile : SourceSimulation data inputs (fun graph a => argumentInRange graph.nodes.size a)
      (compileExpr (graphBackend data) expression) (compileExpr (realBackend data inputs) expression))
    (operationGraph : Argument → Builder ValueRef) (operationReal : Argument → RealBuilder ValueRef)
    (hoperation : ∀ (graph : BuildState) (real : RealState) (argument : Argument)
        (result : ValueRef) (graph' : BuildState), SourceStateRelation data inputs graph real →
      argumentInRange graph.nodes.size argument → operationGraph argument graph = some (result,graph') →
      ∃ real' : RealState, operationReal argument real = some (result,real') ∧
        SourceStateRelation data inputs graph' real' ∧
        graph.nodes.size ≤ graph'.nodes.size ∧ result.node < graph'.nodes.size) :
    SourceSimulation data inputs (fun graph a => argumentInRange graph.nodes.size a)
      (do pure (Argument.ref (← operationGraph (← compileExpr (graphBackend data) expression))))
      (do pure (Argument.ref (← operationReal (← compileExpr (realBackend data inputs) expression)))) := by
  intro graph real result graph' hstate hbuild
  obtain ⟨argument,middleA,hfirst,htail⟩ := source_state_bind_some
    (compileExpr (graphBackend data) expression)
    (fun argument => do pure (Argument.ref (← operationGraph argument))) hbuild
  obtain ⟨value,middleB,hop,hfinish⟩ := source_state_bind_some
    (operationGraph argument) (fun value => pure (Argument.ref value)) htail
  obtain ⟨hr, hg⟩ := source_state_pure_some (Argument.ref value) hfinish
  subst result
  subst graph'
  obtain ⟨realA,hrcompile,hrelA,hgrowthA,hgoodA⟩ := hcompile graph real argument middleA hstate hfirst
  obtain ⟨realB,hrop,hrelB,hgrowthB,hgoodB⟩ := hoperation middleA realA argument value middleB hrelA hgoodA hop
  refine ⟨realB, ?_, hrelB, Nat.le_trans hgrowthA hgrowthB, hgoodB⟩
  apply source_state_bind_of (compileExpr (realBackend data inputs) expression)
    (fun argument => do pure (Argument.ref (← operationReal argument))) hrcompile
  exact source_state_bind_of (operationReal argument) (fun value => pure (Argument.ref value)) hrop rfl

theorem source_compile_binary_real {data : TemplateData} {inputs : Array ℝ}
    (a b : SourceExpr)
    (hcompileA : SourceSimulation data inputs (fun graph value => argumentInRange graph.nodes.size value)
      (compileExpr (graphBackend data) a) (compileExpr (realBackend data inputs) a))
    (hcompileB : SourceSimulation data inputs (fun graph value => argumentInRange graph.nodes.size value)
      (compileExpr (graphBackend data) b) (compileExpr (realBackend data inputs) b))
    (operationGraph : Argument → Argument → Builder ValueRef)
    (operationReal : Argument → Argument → RealBuilder ValueRef)
    (hoperation : ∀ (graph : BuildState) (real : RealState) (left right : Argument)
        (result : ValueRef) (graph' : BuildState), SourceStateRelation data inputs graph real →
      argumentInRange graph.nodes.size left → argumentInRange graph.nodes.size right →
      operationGraph left right graph = some (result,graph') →
      ∃ real' : RealState, operationReal left right real = some (result,real') ∧
        SourceStateRelation data inputs graph' real' ∧
        graph.nodes.size ≤ graph'.nodes.size ∧ result.node < graph'.nodes.size) :
    SourceSimulation data inputs (fun graph value => argumentInRange graph.nodes.size value)
      (do pure (Argument.ref (← operationGraph (← compileExpr (graphBackend data) a)
        (← compileExpr (graphBackend data) b))))
      (do pure (Argument.ref (← operationReal (← compileExpr (realBackend data inputs) a)
        (← compileExpr (realBackend data inputs) b)))) := by
  intro graph real result graph' hstate hbuild
  obtain ⟨left,middleA,hleft,htailA⟩ := source_state_bind_some
    (compileExpr (graphBackend data) a)
    (fun left => do pure (Argument.ref (← operationGraph left (← compileExpr (graphBackend data) b)))) hbuild
  obtain ⟨right,middleB,hright,htailB⟩ := source_state_bind_some
    (compileExpr (graphBackend data) b)
    (fun right => do pure (Argument.ref (← operationGraph left right))) htailA
  obtain ⟨value,middleC,hop,hfinish⟩ := source_state_bind_some
    (operationGraph left right) (fun value => pure (Argument.ref value)) htailB
  obtain ⟨hr, hg⟩ := source_state_pure_some (Argument.ref value) hfinish
  subst result
  subst graph'
  obtain ⟨realA,hrleft,hrelA,hgrowthA,hgoodA⟩ := hcompileA graph real left middleA hstate hleft
  obtain ⟨realB,hrright,hrelB,hgrowthB,hgoodB⟩ := hcompileB middleA realA right middleB hrelA hright
  have hgoodA' := source_argument_mono hgrowthB hgoodA
  obtain ⟨realC,hrop,hrelC,hgrowthC,hgoodC⟩ := hoperation middleB realB left right value middleC
    hrelB hgoodA' hgoodB hop
  refine ⟨realC, ?_, hrelC, Nat.le_trans hgrowthA (Nat.le_trans hgrowthB hgrowthC), hgoodC⟩
  apply source_state_bind_of (compileExpr (realBackend data inputs) a)
    (fun left => do pure (Argument.ref (← operationReal left (← compileExpr (realBackend data inputs) b)))) hrleft
  apply source_state_bind_of (compileExpr (realBackend data inputs) b)
    (fun right => do pure (Argument.ref (← operationReal left right))) hrright
  exact source_state_bind_of (operationReal left right) (fun value => pure (Argument.ref value)) hrop rfl


/-- A checked source primitive preserves the real graph denotation and its literal candidate binding. -/
theorem graphEmit_real_correspondence {data : TemplateData} {inputs : Array ℝ}
    {graph graph' : BuildState} {real : RealState} {operation : Operation}
    {kind : ValueKind} {result : ValueRef}
    (hstate : SourceStateRelation data inputs graph real)
    (hbuild : graphEmit data operation kind graph = some (result,graph'))
    (hcheck : referencesCheck inputs.size graph.nodes.size operation = true) :
    ∃ real' : RealState,
      realEmit data inputs operation kind real = some (result,real') ∧
      SourceStateRelation data inputs graph' real' ∧
      graph.nodes.size ≤ graph'.nodes.size ∧ result.node < graph'.nodes.size := by
  exact source_graphEmit_checked hstate hbuild hcheck

theorem source_checkedUnary_real {data : TemplateData} {inputs : Array ℝ}
    (requireGraph : ValueRef → Builder ValueRef) (requireReal : ValueRef → RealBuilder ValueRef)
    (hrequire : ∀ (graph : BuildState) (real : RealState) (v result : ValueRef) (graph' : BuildState),
      SourceStateRelation data inputs graph real → v.node < graph.nodes.size →
      requireGraph v graph = some (result,graph') →
      ∃ real' : RealState, requireReal v real = some (result,real') ∧
        SourceStateRelation data inputs graph' real' ∧ graph.nodes.size ≤ graph'.nodes.size ∧
        result.node < graph'.nodes.size)
    (operation : ℕ → Operation) (kind : ValueKind)
    (hrefs : ∀ n i, i < n → referencesCheck inputs.size n (operation i) = true)
    {graph graph' : BuildState} {real : RealState} {argument : Argument} {result : ValueRef}
    (hstate : SourceStateRelation data inputs graph real)
    (hvalid : argumentInRange graph.nodes.size argument)
    (hbuild : ((do let v ← sourceRef (graphBackend data) argument
                   let w ← requireGraph v
                   (graphBackend data).emit (operation w.node) kind) : Builder ValueRef)
      graph = some (result,graph')) :
    ∃ real' : RealState,
      ((do let v ← sourceRef (realBackend data inputs) argument
           let w ← requireReal v
           (realBackend data inputs).emit (operation w.node) kind) : RealBuilder ValueRef)
        real = some (result,real') ∧
      SourceStateRelation data inputs graph' real' ∧
      graph.nodes.size ≤ graph'.nodes.size ∧ result.node < graph'.nodes.size := by
  obtain ⟨v,middleA,hfirst,htail⟩ := source_state_bind_some
    (sourceRef (graphBackend data) argument)
    (fun v => do let w ← requireGraph v; (graphBackend data).emit (operation w.node) kind) hbuild
  obtain ⟨w,middleB,hsecond,hfinal⟩ := source_state_bind_some
    (requireGraph v) (fun w => (graphBackend data).emit (operation w.node) kind) htail
  obtain ⟨realA,hrfirst,hrelA,hgrowthA,hgoodA⟩ := source_sourceRef_real hstate hvalid hfirst
  obtain ⟨realB,hrsecond,hrelB,hgrowthB,hgoodB⟩ := hrequire middleA realA v w middleB hrelA hgoodA hsecond
  obtain ⟨realC,hrfinal,hrelC,hgrowthC,hgoodC⟩ := source_graphEmit_checked hrelB hfinal
    (hrefs middleB.nodes.size w.node hgoodB)
  refine ⟨realC, ?_, hrelC, Nat.le_trans hgrowthA (Nat.le_trans hgrowthB hgrowthC), hgoodC⟩
  apply source_state_bind_of (sourceRef (realBackend data inputs) argument)
    (fun v => do let w ← requireReal v; (realBackend data inputs).emit (operation w.node) kind) hrfirst
  exact source_state_bind_of (requireReal v)
    (fun w => (realBackend data inputs).emit (operation w.node) kind) hrsecond hrfinal
end HlawkaSchatten.AboveExponent.Checks.SourceTemplate
