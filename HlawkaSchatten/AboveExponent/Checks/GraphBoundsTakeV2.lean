module
public import HlawkaSchatten.AboveExponent.Checks.NormalizedModelFrameV2
/-! Exact indexing under a bounded prefix, with the default preserved even for short lists. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.NormalizedModelFrame
open ArithmeticGraph

theorem boundsAt_take (nodes : List Node) (n i : ℕ) (hi : i < n) :
    boundsAt (nodes.take n) i = boundsAt nodes i := by
  induction nodes generalizing n i with
  | nil => simp only [List.take_nil]
  | cons node rest ih =>
      cases n with
      | zero => exact (Nat.not_lt_zero _ hi).elim
      | succ n =>
          cases i with
          | zero => rfl
          | succ i =>
              change boundsAt (rest.take n) i = boundsAt rest i
              exact ih n i (Nat.lt_of_succ_lt_succ hi)
end HlawkaSchatten.AboveExponent.Checks.NormalizedModelFrame
