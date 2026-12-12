import Mathlib

def wishpool_target_prop : Prop :=
  let chi : ℕ → ℤ := fun n =>
    let r := n % 11
    if r = 0 then 0
    else if r ∈ ({1, 3, 4, 5, 9} : Finset ℕ) then 1
    else -1
  ∀ x : ℝ, (771862 : ℝ) ≤ x →
    0 < Finset.sum (Finset.Icc (1 : ℕ) ⌊x⌋₊)
      (fun n => (-1 : ℤ) ^ (n + ArithmeticFunction.cardFactors n) * chi n)
