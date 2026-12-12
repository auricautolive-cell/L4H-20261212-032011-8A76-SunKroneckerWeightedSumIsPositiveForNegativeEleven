import SunSparse11Group1733
import SunTargetBridges

open ArithmeticFunction
namespace SunSum

theorem witness11_high (i : ℕ) (hi : i ∈ Finset.Ioc 0 (Nat.sqrt 3349673))
    (hs : chi11 i ≠ 0) :
    table11 (3349673 / i) = groupedStep chi11 11 table11 (3349673 / i) := by
  obtain ⟨hi0, hi1⟩ := Finset.mem_Ioc.mp hi
  have hroot : Nat.sqrt 3349673 = 1830 := by decide +kernel
  rw [hroot] at hi1
  exact prefixRows11Through1830 i hi0 hi1 hs

theorem witness11_prefix (n : ℕ) (h : supportedQuotient chi11 3349673 n) :
    prefixSum (twist chi11 liouville) n = table11 n := by
  have hlo (j : ℕ) (hj : j ≤ Nat.sqrt 3349673) :
      prefixSum (twist chi11 liouville) j = table11 j := by
    have hroot : Nat.sqrt 3349673 = 1830 := by decide +kernel
    rw [hroot] at hj
    exact prefix_eq_table_of_steps chi11 chi11_mul table11 1830
      (by decide +kernel) checkLow11_all j hj
  exact supported_certificate chi11 (P := 11) (by decide) chi11_mod
    chi11_period_zero (by decide +kernel) chi11_mul table11 hlo witness11_high h

theorem witness11_value :
    2 * prefixSum (twist chi11 liouville) (3349673 / 2) =
      prefixSum (twist chi11 liouville) 3349673 := by
  have hhalf : supportedQuotient chi11 3349673 (3349673 / 2) :=
    Or.inr ⟨2, by decide +kernel, rfl⟩
  have hfull : supportedQuotient chi11 3349673 3349673 :=
    Or.inr ⟨1, by decide +kernel, (Nat.div_one _).symm⟩
  rw [witness11_prefix _ hhalf, witness11_prefix _ hfull]
  decide +kernel

end SunSum
