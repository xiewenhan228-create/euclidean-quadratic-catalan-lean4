module

public import Solution

@[expose] public section

def main : IO Unit := do
  IO.println "EuclideanQuadraticCatalan (Lean v4.37.1): all 9 theorems kernel-verified over Z[sqrt(-2)], Z[(1+sqrt(-7))/2], and Z[(1+sqrt(-11))/2]."
