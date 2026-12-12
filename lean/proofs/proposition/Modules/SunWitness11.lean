import SunSmall11
import SunTargetBridges
import SunSparse11B1
import SunSparse11Group5
import SunSparse11Group197
import SunSparse11Group389
import SunSparse11Group581
import SunSparse11Group773
import SunSparse11Group965
import SunSparse11Group1157
import SunSparse11Group1349
import SunSparse11Group1541
import SunSparse11Group1733

open ArithmeticFunction
namespace SunSum

theorem witness11_high (i : ℕ) (hi : i ∈ Finset.Ioc 0 (Nat.sqrt 3349673))
    (hs : chi11 i ≠ 0) :
    table11 (3349673 / i) = groupedStep chi11 11 table11 (3349673 / i) := by
  obtain ⟨hi0, hi1⟩ := Finset.mem_Ioc.mp hi
  have hroot : Nat.sqrt 3349673 = 1830 := by decide +kernel
  rw [hroot] at hi1
  by_cases hi4 : i ≤ 4
  · exact rows11B1 i (by omega) hi4 hs
  by_cases hi52 : i ≤ 52
  · exact rows11B5 i (by omega) hi52 hs
  by_cases hi100 : i ≤ 100
  · exact rows11B53 i (by omega) hi100 hs
  by_cases hi148 : i ≤ 148
  · exact rows11B101 i (by omega) hi148 hs
  by_cases hi196 : i ≤ 196
  · exact rows11B149 i (by omega) hi196 hs
  by_cases hi244 : i ≤ 244
  · exact rows11B197 i (by omega) hi244 hs
  by_cases hi292 : i ≤ 292
  · exact rows11B245 i (by omega) hi292 hs
  by_cases hi340 : i ≤ 340
  · exact rows11B293 i (by omega) hi340 hs
  by_cases hi388 : i ≤ 388
  · exact rows11B341 i (by omega) hi388 hs
  by_cases hi436 : i ≤ 436
  · exact rows11B389 i (by omega) hi436 hs
  by_cases hi484 : i ≤ 484
  · exact rows11B437 i (by omega) hi484 hs
  by_cases hi532 : i ≤ 532
  · exact rows11B485 i (by omega) hi532 hs
  by_cases hi580 : i ≤ 580
  · exact rows11B533 i (by omega) hi580 hs
  by_cases hi628 : i ≤ 628
  · exact rows11B581 i (by omega) hi628 hs
  by_cases hi676 : i ≤ 676
  · exact rows11B629 i (by omega) hi676 hs
  by_cases hi724 : i ≤ 724
  · exact rows11B677 i (by omega) hi724 hs
  by_cases hi772 : i ≤ 772
  · exact rows11B725 i (by omega) hi772 hs
  by_cases hi820 : i ≤ 820
  · exact rows11B773 i (by omega) hi820 hs
  by_cases hi868 : i ≤ 868
  · exact rows11B821 i (by omega) hi868 hs
  by_cases hi916 : i ≤ 916
  · exact rows11B869 i (by omega) hi916 hs
  by_cases hi964 : i ≤ 964
  · exact rows11B917 i (by omega) hi964 hs
  by_cases hi1012 : i ≤ 1012
  · exact rows11B965 i (by omega) hi1012 hs
  by_cases hi1060 : i ≤ 1060
  · exact rows11B1013 i (by omega) hi1060 hs
  by_cases hi1108 : i ≤ 1108
  · exact rows11B1061 i (by omega) hi1108 hs
  by_cases hi1156 : i ≤ 1156
  · exact rows11B1109 i (by omega) hi1156 hs
  by_cases hi1204 : i ≤ 1204
  · exact rows11B1157 i (by omega) hi1204 hs
  by_cases hi1252 : i ≤ 1252
  · exact rows11B1205 i (by omega) hi1252 hs
  by_cases hi1300 : i ≤ 1300
  · exact rows11B1253 i (by omega) hi1300 hs
  by_cases hi1348 : i ≤ 1348
  · exact rows11B1301 i (by omega) hi1348 hs
  by_cases hi1396 : i ≤ 1396
  · exact rows11B1349 i (by omega) hi1396 hs
  by_cases hi1444 : i ≤ 1444
  · exact rows11B1397 i (by omega) hi1444 hs
  by_cases hi1492 : i ≤ 1492
  · exact rows11B1445 i (by omega) hi1492 hs
  by_cases hi1540 : i ≤ 1540
  · exact rows11B1493 i (by omega) hi1540 hs
  by_cases hi1588 : i ≤ 1588
  · exact rows11B1541 i (by omega) hi1588 hs
  by_cases hi1636 : i ≤ 1636
  · exact rows11B1589 i (by omega) hi1636 hs
  by_cases hi1684 : i ≤ 1684
  · exact rows11B1637 i (by omega) hi1684 hs
  by_cases hi1732 : i ≤ 1732
  · exact rows11B1685 i (by omega) hi1732 hs
  by_cases hi1780 : i ≤ 1780
  · exact rows11B1733 i (by omega) hi1780 hs
  by_cases hi1828 : i ≤ 1828
  · exact rows11B1781 i (by omega) hi1828 hs
  exact rows11B1829 i (by omega) hi1 hs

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
