# Below-exponent split reproduction

The job `below-split:all157` verifies seven frozen original data and theorem-source inputs, then regenerates the
157 split Lean files in scratch and compares them byte for byte with the committed sources
([job command](../README.md)). The constructors are the checked originals with the command line and machine paths
removed. All original case, leaf and angle guards and public statements are retained.
Input files include the original declarations; no old checked proof is copied into a new theorem.
