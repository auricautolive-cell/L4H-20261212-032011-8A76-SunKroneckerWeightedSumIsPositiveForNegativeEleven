import SunSparse11B1
import SunData11
import SunSupported

namespace SunSum

theorem step11_5 :
    table11 669934 = groupedStep chi11 11 table11 669934 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 669934 818
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 669934 818) 128 = (1021 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 669934 818) (i + 128)) 128 = (51 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 669934 818) (i + 256)) 128 = (73 : ℤ) := by
    decide +kernel
  have part384 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 669934 818) (i + 384)) 128 = (112 : ℤ) := by
    decide +kernel
  have part512 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 669934 818) (i + 512)) 128 = (122 : ℤ) := by
    decide +kernel
  have part640 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 669934 818) (i + 640)) 128 = (139 : ℤ) := by
    decide +kernel
  have part768 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 669934 818) (i + 768)) 50 = (55 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 669934 818) 256 = (1072 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 669934 818) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 669934 818) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 669934 818) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum384 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 669934 818) 384 = (1145 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 669934 818) 256 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 669934 818) (i + 256)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 669934 818) 256 128
      _ = _ := by rw [sum256, part256]; decide
  have sum512 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 669934 818) 512 = (1257 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 669934 818) 384 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 669934 818) (i + 384)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 669934 818) 384 128
      _ = _ := by rw [sum384, part384]; decide
  have sum640 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 669934 818) 640 = (1379 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 669934 818) 512 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 669934 818) (i + 512)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 669934 818) 512 128
      _ = _ := by rw [sum512, part512]; decide
  have sum768 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 669934 818) 768 = (1518 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 669934 818) 640 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 669934 818) (i + 640)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 669934 818) 640 128
      _ = _ := by rw [sum640, part640]; decide
  have sum818 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 669934 818) 818 = (1573 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 669934 818) 768 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 669934 818) (i + 768)) 50 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 669934 818) 768 50
      _ = _ := by rw [sum768, part768]; decide
  rw [sum818]
  decide +kernel

theorem step11_6 :
    table11 558278 = groupedStep chi11 11 table11 558278 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 558278 747
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 558278 747) 128 = (275 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 558278 747) (i + 128)) 128 = (203 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 558278 747) (i + 256)) 128 = (78 : ℤ) := by
    decide +kernel
  have part384 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 558278 747) (i + 384)) 128 = (70 : ℤ) := by
    decide +kernel
  have part512 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 558278 747) (i + 512)) 128 = (156 : ℤ) := by
    decide +kernel
  have part640 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 558278 747) (i + 640)) 107 = (96 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 558278 747) 256 = (478 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 558278 747) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 558278 747) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 558278 747) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum384 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 558278 747) 384 = (556 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 558278 747) 256 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 558278 747) (i + 256)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 558278 747) 256 128
      _ = _ := by rw [sum256, part256]; decide
  have sum512 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 558278 747) 512 = (626 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 558278 747) 384 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 558278 747) (i + 384)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 558278 747) 384 128
      _ = _ := by rw [sum384, part384]; decide
  have sum640 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 558278 747) 640 = (782 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 558278 747) 512 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 558278 747) (i + 512)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 558278 747) 512 128
      _ = _ := by rw [sum512, part512]; decide
  have sum747 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 558278 747) 747 = (878 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 558278 747) 640 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 558278 747) (i + 640)) 107 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 558278 747) 640 107
      _ = _ := by rw [sum640, part640]; decide
  rw [sum747]
  decide +kernel

theorem step11_7 :
    table11 478524 = groupedStep chi11 11 table11 478524 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 478524 691
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 478524 691) 128 = (71 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 478524 691) (i + 128)) 128 = (118 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 478524 691) (i + 256)) 128 = (101 : ℤ) := by
    decide +kernel
  have part384 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 478524 691) (i + 384)) 128 = (80 : ℤ) := by
    decide +kernel
  have part512 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 478524 691) (i + 512)) 128 = (188 : ℤ) := by
    decide +kernel
  have part640 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 478524 691) (i + 640)) 51 = (24 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 478524 691) 256 = (189 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 478524 691) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 478524 691) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 478524 691) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum384 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 478524 691) 384 = (290 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 478524 691) 256 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 478524 691) (i + 256)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 478524 691) 256 128
      _ = _ := by rw [sum256, part256]; decide
  have sum512 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 478524 691) 512 = (370 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 478524 691) 384 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 478524 691) (i + 384)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 478524 691) 384 128
      _ = _ := by rw [sum384, part384]; decide
  have sum640 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 478524 691) 640 = (558 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 478524 691) 512 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 478524 691) (i + 512)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 478524 691) 512 128
      _ = _ := by rw [sum512, part512]; decide
  have sum691 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 478524 691) 691 = (582 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 478524 691) 640 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 478524 691) (i + 640)) 51 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 478524 691) 640 51
      _ = _ := by rw [sum640, part640]; decide
  rw [sum691]
  decide +kernel

theorem step11_8 :
    table11 418709 = groupedStep chi11 11 table11 418709 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 418709 647
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 418709 647) 128 = (224 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 418709 647) (i + 128)) 128 = (175 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 418709 647) (i + 256)) 128 = (118 : ℤ) := by
    decide +kernel
  have part384 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 418709 647) (i + 384)) 128 = (44 : ℤ) := by
    decide +kernel
  have part512 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 418709 647) (i + 512)) 128 = (192 : ℤ) := by
    decide +kernel
  have part640 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 418709 647) (i + 640)) 7 = (-46 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 418709 647) 256 = (399 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 418709 647) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 418709 647) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 418709 647) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum384 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 418709 647) 384 = (517 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 418709 647) 256 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 418709 647) (i + 256)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 418709 647) 256 128
      _ = _ := by rw [sum256, part256]; decide
  have sum512 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 418709 647) 512 = (561 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 418709 647) 384 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 418709 647) (i + 384)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 418709 647) 384 128
      _ = _ := by rw [sum384, part384]; decide
  have sum640 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 418709 647) 640 = (753 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 418709 647) 512 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 418709 647) (i + 512)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 418709 647) 512 128
      _ = _ := by rw [sum512, part512]; decide
  have sum647 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 418709 647) 647 = (707 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 418709 647) 640 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 418709 647) (i + 640)) 7 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 418709 647) 640 7
      _ = _ := by rw [sum640, part640]; decide
  rw [sum647]
  decide +kernel

theorem step11_9 :
    table11 372185 = groupedStep chi11 11 table11 372185 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 372185 610
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 372185 610) 128 = (188 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 372185 610) (i + 128)) 128 = (112 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 372185 610) (i + 256)) 128 = (142 : ℤ) := by
    decide +kernel
  have part384 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 372185 610) (i + 384)) 128 = (60 : ℤ) := by
    decide +kernel
  have part512 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 372185 610) (i + 512)) 98 = (128 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 372185 610) 256 = (300 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 372185 610) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 372185 610) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 372185 610) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum384 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 372185 610) 384 = (442 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 372185 610) 256 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 372185 610) (i + 256)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 372185 610) 256 128
      _ = _ := by rw [sum256, part256]; decide
  have sum512 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 372185 610) 512 = (502 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 372185 610) 384 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 372185 610) (i + 384)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 372185 610) 384 128
      _ = _ := by rw [sum384, part384]; decide
  have sum610 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 372185 610) 610 = (630 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 372185 610) 512 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 372185 610) (i + 512)) 98 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 372185 610) 512 98
      _ = _ := by rw [sum512, part512]; decide
  rw [sum610]
  decide +kernel

theorem step11_10 :
    table11 334967 = groupedStep chi11 11 table11 334967 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 334967 578
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 334967 578) 128 = (479 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 334967 578) (i + 128)) 128 = (115 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 334967 578) (i + 256)) 128 = (90 : ℤ) := by
    decide +kernel
  have part384 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 334967 578) (i + 384)) 128 = (74 : ℤ) := by
    decide +kernel
  have part512 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 334967 578) (i + 512)) 66 = (92 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 334967 578) 256 = (594 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 334967 578) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 334967 578) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 334967 578) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum384 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 334967 578) 384 = (684 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 334967 578) 256 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 334967 578) (i + 256)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 334967 578) 256 128
      _ = _ := by rw [sum256, part256]; decide
  have sum512 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 334967 578) 512 = (758 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 334967 578) 384 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 334967 578) (i + 384)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 334967 578) 384 128
      _ = _ := by rw [sum384, part384]; decide
  have sum578 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 334967 578) 578 = (850 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 334967 578) 512 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 334967 578) (i + 512)) 66 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 334967 578) 512 66
      _ = _ := by rw [sum512, part512]; decide
  rw [sum578]
  decide +kernel

theorem step11_12 :
    table11 279139 = groupedStep chi11 11 table11 279139 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 279139 528
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 279139 528) 128 = (-67 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 279139 528) (i + 128)) 128 = (103 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 279139 528) (i + 256)) 128 = (137 : ℤ) := by
    decide +kernel
  have part384 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 279139 528) (i + 384)) 128 = (130 : ℤ) := by
    decide +kernel
  have part512 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 279139 528) (i + 512)) 16 = (-4 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 279139 528) 256 = (36 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 279139 528) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 279139 528) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 279139 528) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum384 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 279139 528) 384 = (173 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 279139 528) 256 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 279139 528) (i + 256)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 279139 528) 256 128
      _ = _ := by rw [sum256, part256]; decide
  have sum512 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 279139 528) 512 = (303 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 279139 528) 384 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 279139 528) (i + 384)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 279139 528) 384 128
      _ = _ := by rw [sum384, part384]; decide
  have sum528 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 279139 528) 528 = (299 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 279139 528) 512 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 279139 528) (i + 512)) 16 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 279139 528) 512 16
      _ = _ := by rw [sum512, part512]; decide
  rw [sum528]
  decide +kernel

theorem step11_13 :
    table11 257667 = groupedStep chi11 11 table11 257667 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 257667 507
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 257667 507) 128 = (-228 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 257667 507) (i + 128)) 128 = (143 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 257667 507) (i + 256)) 128 = (100 : ℤ) := by
    decide +kernel
  have part384 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 257667 507) (i + 384)) 123 = (110 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 257667 507) 256 = (-85 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 257667 507) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 257667 507) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 257667 507) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum384 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 257667 507) 384 = (15 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 257667 507) 256 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 257667 507) (i + 256)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 257667 507) 256 128
      _ = _ := by rw [sum256, part256]; decide
  have sum507 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 257667 507) 507 = (125 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 257667 507) 384 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 257667 507) (i + 384)) 123 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 257667 507) 384 123
      _ = _ := by rw [sum384, part384]; decide
  rw [sum507]
  decide +kernel

theorem step11_14 :
    table11 239262 = groupedStep chi11 11 table11 239262 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 239262 489
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 239262 489) 128 = (-240 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 239262 489) (i + 128)) 128 = (154 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 239262 489) (i + 256)) 128 = (161 : ℤ) := by
    decide +kernel
  have part384 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 239262 489) (i + 384)) 105 = (-8 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 239262 489) 256 = (-86 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 239262 489) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 239262 489) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 239262 489) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum384 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 239262 489) 384 = (75 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 239262 489) 256 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 239262 489) (i + 256)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 239262 489) 256 128
      _ = _ := by rw [sum256, part256]; decide
  have sum489 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 239262 489) 489 = (67 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 239262 489) 384 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 239262 489) (i + 384)) 105 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 239262 489) 384 105
      _ = _ := by rw [sum384, part384]; decide
  rw [sum489]
  decide +kernel

theorem step11_15 :
    table11 223311 = groupedStep chi11 11 table11 223311 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 223311 472
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 223311 472) 128 = (-275 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 223311 472) (i + 128)) 128 = (94 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 223311 472) (i + 256)) 128 = (187 : ℤ) := by
    decide +kernel
  have part384 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 223311 472) (i + 384)) 88 = (54 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 223311 472) 256 = (-181 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 223311 472) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 223311 472) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 223311 472) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum384 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 223311 472) 384 = (6 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 223311 472) 256 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 223311 472) (i + 256)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 223311 472) 256 128
      _ = _ := by rw [sum256, part256]; decide
  have sum472 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 223311 472) 472 = (60 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 223311 472) 384 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 223311 472) (i + 384)) 88 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 223311 472) 384 88
      _ = _ := by rw [sum384, part384]; decide
  rw [sum472]
  decide +kernel

theorem step11_16 :
    table11 209354 = groupedStep chi11 11 table11 209354 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 209354 457
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 209354 457) 128 = (72 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 209354 457) (i + 128)) 128 = (89 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 209354 457) (i + 256)) 128 = (163 : ℤ) := by
    decide +kernel
  have part384 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 209354 457) (i + 384)) 73 = (18 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 209354 457) 256 = (161 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 209354 457) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 209354 457) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 209354 457) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum384 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 209354 457) 384 = (324 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 209354 457) 256 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 209354 457) (i + 256)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 209354 457) 256 128
      _ = _ := by rw [sum256, part256]; decide
  have sum457 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 209354 457) 457 = (342 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 209354 457) 384 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 209354 457) (i + 384)) 73 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 209354 457) 384 73
      _ = _ := by rw [sum384, part384]; decide
  rw [sum457]
  decide +kernel

theorem step11_17 :
    table11 197039 = groupedStep chi11 11 table11 197039 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 197039 443
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 197039 443) 128 = (-13 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 197039 443) (i + 128)) 128 = (144 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 197039 443) (i + 256)) 128 = (188 : ℤ) := by
    decide +kernel
  have part384 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 197039 443) (i + 384)) 59 = (-18 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 197039 443) 256 = (131 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 197039 443) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 197039 443) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 197039 443) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum384 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 197039 443) 384 = (319 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 197039 443) 256 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 197039 443) (i + 256)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 197039 443) 256 128
      _ = _ := by rw [sum256, part256]; decide
  have sum443 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 197039 443) 443 = (301 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 197039 443) 384 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 197039 443) (i + 384)) 59 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 197039 443) 384 59
      _ = _ := by rw [sum384, part384]; decide
  rw [sum443]
  decide +kernel

theorem step11_18 :
    table11 186092 = groupedStep chi11 11 table11 186092 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 186092 431
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 186092 431) 128 = (41 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 186092 431) (i + 128)) 128 = (100 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 186092 431) (i + 256)) 128 = (130 : ℤ) := by
    decide +kernel
  have part384 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 186092 431) (i + 384)) 47 = (46 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 186092 431) 256 = (141 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 186092 431) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 186092 431) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 186092 431) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum384 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 186092 431) 384 = (271 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 186092 431) 256 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 186092 431) (i + 256)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 186092 431) 256 128
      _ = _ := by rw [sum256, part256]; decide
  have sum431 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 186092 431) 431 = (317 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 186092 431) 384 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 186092 431) (i + 384)) 47 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 186092 431) 384 47
      _ = _ := by rw [sum384, part384]; decide
  rw [sum431]
  decide +kernel

theorem step11_19 :
    table11 176298 = groupedStep chi11 11 table11 176298 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 176298 419
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 176298 419) 128 = (120 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 176298 419) (i + 128)) 128 = (147 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 176298 419) (i + 256)) 128 = (154 : ℤ) := by
    decide +kernel
  have part384 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 176298 419) (i + 384)) 35 = (-22 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 176298 419) 256 = (267 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 176298 419) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 176298 419) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 176298 419) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum384 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 176298 419) 384 = (421 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 176298 419) 256 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 176298 419) (i + 256)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 176298 419) 256 128
      _ = _ := by rw [sum256, part256]; decide
  have sum419 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 176298 419) 419 = (399 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 176298 419) 384 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 176298 419) (i + 384)) 35 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 176298 419) 384 35
      _ = _ := by rw [sum384, part384]; decide
  rw [sum419]
  decide +kernel

theorem step11_20 :
    table11 167483 = groupedStep chi11 11 table11 167483 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 167483 409
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 167483 409) 128 = (233 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 167483 409) (i + 128)) 128 = (118 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 167483 409) (i + 256)) 128 = (183 : ℤ) := by
    decide +kernel
  have part384 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 167483 409) (i + 384)) 25 = (-24 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 167483 409) 256 = (351 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 167483 409) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 167483 409) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 167483 409) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum384 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 167483 409) 384 = (534 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 167483 409) 256 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 167483 409) (i + 256)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 167483 409) 256 128
      _ = _ := by rw [sum256, part256]; decide
  have sum409 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 167483 409) 409 = (510 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 167483 409) 384 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 167483 409) (i + 384)) 25 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 167483 409) 384 25
      _ = _ := by rw [sum384, part384]; decide
  rw [sum409]
  decide +kernel

theorem step11_21 :
    table11 159508 = groupedStep chi11 11 table11 159508 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 159508 399
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 159508 399) 128 = (67 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 159508 399) (i + 128)) 128 = (122 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 159508 399) (i + 256)) 128 = (103 : ℤ) := by
    decide +kernel
  have part384 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 159508 399) (i + 384)) 15 = (-4 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 159508 399) 256 = (189 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 159508 399) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 159508 399) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 159508 399) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum384 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 159508 399) 384 = (292 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 159508 399) 256 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 159508 399) (i + 256)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 159508 399) 256 128
      _ = _ := by rw [sum256, part256]; decide
  have sum399 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 159508 399) 399 = (288 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 159508 399) 384 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 159508 399) (i + 384)) 15 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 159508 399) 384 15
      _ = _ := by rw [sum384, part384]; decide
  rw [sum399]
  decide +kernel

theorem step11_23 :
    table11 145637 = groupedStep chi11 11 table11 145637 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 145637 381
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 145637 381) 128 = (-73 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 145637 381) (i + 128)) 128 = (163 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 145637 381) (i + 256)) 125 = (76 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 145637 381) 256 = (90 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 145637 381) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 145637 381) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 145637 381) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum381 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 145637 381) 381 = (166 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 145637 381) 256 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 145637 381) (i + 256)) 125 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 145637 381) 256 125
      _ = _ := by rw [sum256, part256]; decide
  rw [sum381]
  decide +kernel

theorem step11_24 :
    table11 139569 = groupedStep chi11 11 table11 139569 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 139569 373
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 139569 373) 128 = (-51 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 139569 373) (i + 128)) 128 = (127 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 139569 373) (i + 256)) 117 = (109 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 139569 373) 256 = (76 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 139569 373) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 139569 373) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 139569 373) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum373 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 139569 373) 373 = (185 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 139569 373) 256 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 139569 373) (i + 256)) 117 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 139569 373) 256 117
      _ = _ := by rw [sum256, part256]; decide
  rw [sum373]
  decide +kernel

theorem step11_25 :
    table11 133986 = groupedStep chi11 11 table11 133986 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 133986 366
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 133986 366) 128 = (-75 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 133986 366) (i + 128)) 128 = (132 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 133986 366) (i + 256)) 110 = (77 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 133986 366) 256 = (57 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 133986 366) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 133986 366) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 133986 366) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum366 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 133986 366) 366 = (134 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 133986 366) 256 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 133986 366) (i + 256)) 110 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 133986 366) 256 110
      _ = _ := by rw [sum256, part256]; decide
  rw [sum366]
  decide +kernel

theorem step11_26 :
    table11 128833 = groupedStep chi11 11 table11 128833 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 128833 358
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 128833 358) 128 = (-86 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 128833 358) (i + 128)) 128 = (166 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 128833 358) (i + 256)) 102 = (73 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 128833 358) 256 = (80 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 128833 358) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 128833 358) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 128833 358) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum358 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 128833 358) 358 = (153 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 128833 358) 256 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 128833 358) (i + 256)) 102 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 128833 358) 256 102
      _ = _ := by rw [sum256, part256]; decide
  rw [sum358]
  decide +kernel

theorem step11_27 :
    table11 124061 = groupedStep chi11 11 table11 124061 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 124061 352
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 124061 352) 128 = (-70 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 124061 352) (i + 128)) 128 = (121 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 124061 352) (i + 256)) 96 = (68 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 124061 352) 256 = (51 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 124061 352) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 124061 352) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 124061 352) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum352 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 124061 352) 352 = (119 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 124061 352) 256 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 124061 352) (i + 256)) 96 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 124061 352) 256 96
      _ = _ := by rw [sum256, part256]; decide
  rw [sum352]
  decide +kernel

theorem step11_28 :
    table11 119631 = groupedStep chi11 11 table11 119631 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 119631 345
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 119631 345) 128 = (-68 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 119631 345) (i + 128)) 128 = (114 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 119631 345) (i + 256)) 89 = (70 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 119631 345) 256 = (46 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 119631 345) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 119631 345) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 119631 345) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum345 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 119631 345) 345 = (116 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 119631 345) 256 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 119631 345) (i + 256)) 89 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 119631 345) 256 89
      _ = _ := by rw [sum256, part256]; decide
  rw [sum345]
  decide +kernel

theorem step11_29 :
    table11 115505 = groupedStep chi11 11 table11 115505 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 115505 339
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 115505 339) 128 = (-18 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 115505 339) (i + 128)) 128 = (99 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 115505 339) (i + 256)) 83 = (96 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 115505 339) 256 = (81 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 115505 339) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 115505 339) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 115505 339) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum339 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 115505 339) 339 = (177 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 115505 339) 256 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 115505 339) (i + 256)) 83 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 115505 339) 256 83
      _ = _ := by rw [sum256, part256]; decide
  rw [sum339]
  decide +kernel

theorem step11_30 :
    table11 111655 = groupedStep chi11 11 table11 111655 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 111655 334
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 111655 334) 128 = (-67 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 111655 334) (i + 128)) 128 = (148 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 111655 334) (i + 256)) 78 = (48 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 111655 334) 256 = (81 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 111655 334) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 111655 334) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 111655 334) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum334 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 111655 334) 334 = (129 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 111655 334) 256 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 111655 334) (i + 256)) 78 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 111655 334) 256 78
      _ = _ := by rw [sum256, part256]; decide
  rw [sum334]
  decide +kernel

theorem step11_31 :
    table11 108053 = groupedStep chi11 11 table11 108053 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 108053 328
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 108053 328) 128 = (60 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 108053 328) (i + 128)) 128 = (105 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 108053 328) (i + 256)) 72 = (85 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 108053 328) 256 = (165 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 108053 328) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 108053 328) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 108053 328) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum328 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 108053 328) 328 = (250 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 108053 328) 256 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 108053 328) (i + 256)) 72 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 108053 328) 256 72
      _ = _ := by rw [sum256, part256]; decide
  rw [sum328]
  decide +kernel

theorem step11_32 :
    table11 104677 = groupedStep chi11 11 table11 104677 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 104677 323
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 104677 323) 128 = (136 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 104677 323) (i + 128)) 128 = (88 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 104677 323) (i + 256)) 67 = (71 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 104677 323) 256 = (224 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 104677 323) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 104677 323) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 104677 323) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum323 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 104677 323) 323 = (295 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 104677 323) 256 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 104677 323) (i + 256)) 67 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 104677 323) 256 67
      _ = _ := by rw [sum256, part256]; decide
  rw [sum323]
  decide +kernel

theorem step11_34 :
    table11 98519 = groupedStep chi11 11 table11 98519 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 98519 313
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 98519 313) 128 = (152 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 98519 313) (i + 128)) 128 = (95 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 98519 313) (i + 256)) 57 = (82 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 98519 313) 256 = (247 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 98519 313) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 98519 313) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 98519 313) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum313 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 98519 313) 313 = (329 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 98519 313) 256 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 98519 313) (i + 256)) 57 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 98519 313) 256 57
      _ = _ := by rw [sum256, part256]; decide
  rw [sum313]
  decide +kernel

theorem step11_35 :
    table11 95704 = groupedStep chi11 11 table11 95704 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 95704 309
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 95704 309) 128 = (245 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 95704 309) (i + 128)) 128 = (91 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 95704 309) (i + 256)) 53 = (50 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 95704 309) 256 = (336 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 95704 309) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 95704 309) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 95704 309) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum309 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 95704 309) 309 = (386 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 95704 309) 256 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 95704 309) (i + 256)) 53 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 95704 309) 256 53
      _ = _ := by rw [sum256, part256]; decide
  rw [sum309]
  decide +kernel

theorem step11_36 :
    table11 93046 = groupedStep chi11 11 table11 93046 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 93046 305
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 93046 305) 128 = (183 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 93046 305) (i + 128)) 128 = (100 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 93046 305) (i + 256)) 49 = (61 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 93046 305) 256 = (283 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 93046 305) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 93046 305) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 93046 305) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum305 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 93046 305) 305 = (344 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 93046 305) 256 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 93046 305) (i + 256)) 49 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 93046 305) 256 49
      _ = _ := by rw [sum256, part256]; decide
  rw [sum305]
  decide +kernel

theorem step11_37 :
    table11 90531 = groupedStep chi11 11 table11 90531 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 90531 300
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 90531 300) 128 = (180 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 90531 300) (i + 128)) 128 = (104 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 90531 300) (i + 256)) 44 = (57 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 90531 300) 256 = (284 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 90531 300) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 90531 300) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 90531 300) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum300 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 90531 300) 300 = (341 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 90531 300) 256 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 90531 300) (i + 256)) 44 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 90531 300) 256 44
      _ = _ := by rw [sum256, part256]; decide
  rw [sum300]
  decide +kernel

theorem step11_38 :
    table11 88149 = groupedStep chi11 11 table11 88149 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 88149 296
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 88149 296) 128 = (218 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 88149 296) (i + 128)) 128 = (122 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 88149 296) (i + 256)) 40 = (32 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 88149 296) 256 = (340 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 88149 296) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 88149 296) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 88149 296) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum296 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 88149 296) 296 = (372 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 88149 296) 256 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 88149 296) (i + 256)) 40 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 88149 296) 256 40
      _ = _ := by rw [sum256, part256]; decide
  rw [sum296]
  decide +kernel

theorem step11_39 :
    table11 85889 = groupedStep chi11 11 table11 85889 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 85889 293
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 85889 293) 128 = (337 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 85889 293) (i + 128)) 128 = (103 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 85889 293) (i + 256)) 37 = (19 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 85889 293) 256 = (440 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 85889 293) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 85889 293) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 85889 293) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum293 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 85889 293) 293 = (459 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 85889 293) 256 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 85889 293) (i + 256)) 37 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 85889 293) 256 37
      _ = _ := by rw [sum256, part256]; decide
  rw [sum293]
  decide +kernel

theorem step11_40 :
    table11 83741 = groupedStep chi11 11 table11 83741 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 83741 289
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 83741 289) 128 = (308 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 83741 289) (i + 128)) 128 = (132 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 83741 289) (i + 256)) 33 = (11 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 83741 289) 256 = (440 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 83741 289) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 83741 289) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 83741 289) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum289 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 83741 289) 289 = (451 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 83741 289) 256 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 83741 289) (i + 256)) 33 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 83741 289) 256 33
      _ = _ := by rw [sum256, part256]; decide
  rw [sum289]
  decide +kernel

theorem step11_41 :
    table11 81699 = groupedStep chi11 11 table11 81699 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 81699 285
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 81699 285) 128 = (253 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 81699 285) (i + 128)) 128 = (127 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 81699 285) (i + 256)) 29 = (32 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 81699 285) 256 = (380 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 81699 285) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 81699 285) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 81699 285) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum285 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 81699 285) 285 = (412 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 81699 285) 256 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 81699 285) (i + 256)) 29 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 81699 285) 256 29
      _ = _ := by rw [sum256, part256]; decide
  rw [sum285]
  decide +kernel

theorem step11_42 :
    table11 79754 = groupedStep chi11 11 table11 79754 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 79754 282
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 79754 282) 128 = (153 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 79754 282) (i + 128)) 128 = (108 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 79754 282) (i + 256)) 26 = (45 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 79754 282) 256 = (261 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 79754 282) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 79754 282) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 79754 282) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum282 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 79754 282) 282 = (306 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 79754 282) 256 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 79754 282) (i + 256)) 26 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 79754 282) 256 26
      _ = _ := by rw [sum256, part256]; decide
  rw [sum282]
  decide +kernel

theorem step11_43 :
    table11 77899 = groupedStep chi11 11 table11 77899 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 77899 279
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 77899 279) 128 = (176 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 77899 279) (i + 128)) 128 = (133 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 77899 279) (i + 256)) 23 = (1 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 77899 279) 256 = (309 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 77899 279) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 77899 279) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 77899 279) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum279 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 77899 279) 279 = (310 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 77899 279) 256 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 77899 279) (i + 256)) 23 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 77899 279) 256 23
      _ = _ := by rw [sum256, part256]; decide
  rw [sum279]
  decide +kernel

theorem step11_45 :
    table11 74437 = groupedStep chi11 11 table11 74437 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 74437 272
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 74437 272) 128 = (244 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 74437 272) (i + 128)) 128 = (114 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 74437 272) (i + 256)) 16 = (8 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 74437 272) 256 = (358 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 74437 272) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 74437 272) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 74437 272) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum272 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 74437 272) 272 = (366 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 74437 272) 256 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 74437 272) (i + 256)) 16 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 74437 272) 256 16
      _ = _ := by rw [sum256, part256]; decide
  rw [sum272]
  decide +kernel

theorem step11_46 :
    table11 72818 = groupedStep chi11 11 table11 72818 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 72818 269
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 72818 269) 128 = (217 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 72818 269) (i + 128)) 128 = (99 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 72818 269) (i + 256)) 13 = (31 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 72818 269) 256 = (316 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 72818 269) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 72818 269) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 72818 269) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum269 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 72818 269) 269 = (347 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 72818 269) 256 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 72818 269) (i + 256)) 13 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 72818 269) 256 13
      _ = _ := by rw [sum256, part256]; decide
  rw [sum269]
  decide +kernel

theorem step11_47 :
    table11 71269 = groupedStep chi11 11 table11 71269 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 71269 266
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 71269 266) 128 = (199 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 71269 266) (i + 128)) 128 = (112 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 71269 266) (i + 256)) 10 = (21 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 71269 266) 256 = (311 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 71269 266) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 71269 266) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 71269 266) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum266 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 71269 266) 266 = (332 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 71269 266) 256 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 71269 266) (i + 256)) 10 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 71269 266) 256 10
      _ = _ := by rw [sum256, part256]; decide
  rw [sum266]
  decide +kernel

theorem step11_48 :
    table11 69784 = groupedStep chi11 11 table11 69784 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 69784 264
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 69784 264) 128 = (206 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 69784 264) (i + 128)) 128 = (106 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 69784 264) (i + 256)) 8 = (12 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 69784 264) 256 = (312 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 69784 264) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 69784 264) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 69784 264) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum264 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 69784 264) 264 = (324 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 69784 264) 256 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 69784 264) (i + 256)) 8 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 69784 264) 256 8
      _ = _ := by rw [sum256, part256]; decide
  rw [sum264]
  decide +kernel

theorem step11_49 :
    table11 68360 = groupedStep chi11 11 table11 68360 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 68360 261
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 68360 261) 128 = (248 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 68360 261) (i + 128)) 128 = (106 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 68360 261) (i + 256)) 5 = (2 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 68360 261) 256 = (354 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 68360 261) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 68360 261) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 68360 261) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum261 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 68360 261) 261 = (356 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 68360 261) 256 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 68360 261) (i + 256)) 5 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 68360 261) 256 5
      _ = _ := by rw [sum256, part256]; decide
  rw [sum261]
  decide +kernel

theorem step11_50 :
    table11 66993 = groupedStep chi11 11 table11 66993 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 66993 258
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 66993 258) 128 = (154 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 66993 258) (i + 128)) 128 = (131 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 66993 258) (i + 256)) 2 = (6 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 66993 258) 256 = (285 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 66993 258) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 66993 258) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 66993 258) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum258 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 66993 258) 258 = (291 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 66993 258) 256 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 66993 258) (i + 256)) 2 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 66993 258) 256 2
      _ = _ := by rw [sum256, part256]; decide
  rw [sum258]
  decide +kernel

theorem step11_51 :
    table11 65679 = groupedStep chi11 11 table11 65679 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 65679 256
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 65679 256) 128 = (235 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 65679 256) (i + 128)) 128 = (72 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 65679 256) 256 = (307 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 65679 256) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 65679 256) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 65679 256) 128 128
      _ = _ := by rw [part0, part128]; decide
  rw [sum256]
  decide +kernel

theorem step11_52 :
    table11 64416 = groupedStep chi11 11 table11 64416 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 64416 253
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 64416 253) 128 = (195 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 64416 253) (i + 128)) 125 = (111 : ℤ) := by
    decide +kernel
  have sum253 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 64416 253) 253 = (306 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 64416 253) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 64416 253) (i + 128)) 125 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 64416 253) 128 125
      _ = _ := by rw [part0, part128]; decide
  rw [sum253]
  decide +kernel

theorem rows11B5 (i : ℕ) (hlo : 5 ≤ i) (hhi : i ≤ 52)
    (hs : chi11 i ≠ 0) :
    table11 (3349673 / i) = groupedStep chi11 11 table11 (3349673 / i) := by
  interval_cases i
  · exact step11_5
  · exact step11_6
  · exact step11_7
  · exact step11_8
  · exact step11_9
  · exact step11_10
  · exact (hs (by decide +kernel)).elim
  · exact step11_12
  · exact step11_13
  · exact step11_14
  · exact step11_15
  · exact step11_16
  · exact step11_17
  · exact step11_18
  · exact step11_19
  · exact step11_20
  · exact step11_21
  · exact (hs (by decide +kernel)).elim
  · exact step11_23
  · exact step11_24
  · exact step11_25
  · exact step11_26
  · exact step11_27
  · exact step11_28
  · exact step11_29
  · exact step11_30
  · exact step11_31
  · exact step11_32
  · exact (hs (by decide +kernel)).elim
  · exact step11_34
  · exact step11_35
  · exact step11_36
  · exact step11_37
  · exact step11_38
  · exact step11_39
  · exact step11_40
  · exact step11_41
  · exact step11_42
  · exact step11_43
  · exact (hs (by decide +kernel)).elim
  · exact step11_45
  · exact step11_46
  · exact step11_47
  · exact step11_48
  · exact step11_49
  · exact step11_50
  · exact step11_51
  · exact step11_52


theorem step11_53 :
    table11 63201 = groupedStep chi11 11 table11 63201 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 63201 251
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 63201 251) 128 = (212 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 63201 251) (i + 128)) 123 = (86 : ℤ) := by
    decide +kernel
  have sum251 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 63201 251) 251 = (298 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 63201 251) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 63201 251) (i + 128)) 123 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 63201 251) 128 123
      _ = _ := by rw [part0, part128]; decide
  rw [sum251]
  decide +kernel

theorem step11_54 :
    table11 62030 = groupedStep chi11 11 table11 62030 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 62030 249
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 62030 249) 128 = (185 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 62030 249) (i + 128)) 121 = (108 : ℤ) := by
    decide +kernel
  have sum249 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 62030 249) 249 = (293 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 62030 249) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 62030 249) (i + 128)) 121 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 62030 249) 128 121
      _ = _ := by rw [part0, part128]; decide
  rw [sum249]
  decide +kernel

theorem step11_56 :
    table11 59815 = groupedStep chi11 11 table11 59815 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 59815 244
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 59815 244) 128 = (156 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 59815 244) (i + 128)) 116 = (96 : ℤ) := by
    decide +kernel
  have sum244 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 59815 244) 244 = (252 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 59815 244) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 59815 244) (i + 128)) 116 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 59815 244) 128 116
      _ = _ := by rw [part0, part128]; decide
  rw [sum244]
  decide +kernel

theorem step11_57 :
    table11 58766 = groupedStep chi11 11 table11 58766 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 58766 242
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 58766 242) 128 = (119 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 58766 242) (i + 128)) 114 = (81 : ℤ) := by
    decide +kernel
  have sum242 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 58766 242) 242 = (200 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 58766 242) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 58766 242) (i + 128)) 114 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 58766 242) 128 114
      _ = _ := by rw [part0, part128]; decide
  rw [sum242]
  decide +kernel

theorem step11_58 :
    table11 57752 = groupedStep chi11 11 table11 57752 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 57752 240
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 57752 240) 128 = (138 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 57752 240) (i + 128)) 112 = (110 : ℤ) := by
    decide +kernel
  have sum240 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 57752 240) 240 = (248 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 57752 240) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 57752 240) (i + 128)) 112 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 57752 240) 128 112
      _ = _ := by rw [part0, part128]; decide
  rw [sum240]
  decide +kernel

theorem step11_59 :
    table11 56774 = groupedStep chi11 11 table11 56774 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 56774 238
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 56774 238) 128 = (154 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 56774 238) (i + 128)) 110 = (113 : ℤ) := by
    decide +kernel
  have sum238 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 56774 238) 238 = (267 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 56774 238) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 56774 238) (i + 128)) 110 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 56774 238) 128 110
      _ = _ := by rw [part0, part128]; decide
  rw [sum238]
  decide +kernel

theorem step11_60 :
    table11 55827 = groupedStep chi11 11 table11 55827 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 55827 236
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 55827 236) 128 = (94 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 55827 236) (i + 128)) 108 = (112 : ℤ) := by
    decide +kernel
  have sum236 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 55827 236) 236 = (206 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 55827 236) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 55827 236) (i + 128)) 108 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 55827 236) 128 108
      _ = _ := by rw [part0, part128]; decide
  rw [sum236]
  decide +kernel

theorem step11_61 :
    table11 54912 = groupedStep chi11 11 table11 54912 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 54912 234
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 54912 234) 128 = (126 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 54912 234) (i + 128)) 106 = (74 : ℤ) := by
    decide +kernel
  have sum234 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 54912 234) 234 = (200 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 54912 234) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 54912 234) (i + 128)) 106 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 54912 234) 128 106
      _ = _ := by rw [part0, part128]; decide
  rw [sum234]
  decide +kernel

theorem step11_62 :
    table11 54026 = groupedStep chi11 11 table11 54026 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 54026 232
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 54026 232) 128 = (160 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 54026 232) (i + 128)) 104 = (85 : ℤ) := by
    decide +kernel
  have sum232 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 54026 232) 232 = (245 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 54026 232) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 54026 232) (i + 128)) 104 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 54026 232) 128 104
      _ = _ := by rw [part0, part128]; decide
  rw [sum232]
  decide +kernel

theorem step11_63 :
    table11 53169 = groupedStep chi11 11 table11 53169 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 53169 230
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 53169 230) 128 = (154 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 53169 230) (i + 128)) 102 = (84 : ℤ) := by
    decide +kernel
  have sum230 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 53169 230) 230 = (238 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 53169 230) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 53169 230) (i + 128)) 102 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 53169 230) 128 102
      _ = _ := by rw [part0, part128]; decide
  rw [sum230]
  decide +kernel

theorem step11_64 :
    table11 52338 = groupedStep chi11 11 table11 52338 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 52338 228
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 52338 228) 128 = (190 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 52338 228) (i + 128)) 100 = (86 : ℤ) := by
    decide +kernel
  have sum228 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 52338 228) 228 = (276 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 52338 228) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 52338 228) (i + 128)) 100 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 52338 228) 128 100
      _ = _ := by rw [part0, part128]; decide
  rw [sum228]
  decide +kernel

theorem step11_65 :
    table11 51533 = groupedStep chi11 11 table11 51533 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 51533 227
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 51533 227) 128 = (219 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 51533 227) (i + 128)) 99 = (70 : ℤ) := by
    decide +kernel
  have sum227 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 51533 227) 227 = (289 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 51533 227) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 51533 227) (i + 128)) 99 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 51533 227) 128 99
      _ = _ := by rw [part0, part128]; decide
  rw [sum227]
  decide +kernel

theorem step11_67 :
    table11 49995 = groupedStep chi11 11 table11 49995 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 49995 223
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 49995 223) 128 = (249 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 49995 223) (i + 128)) 95 = (85 : ℤ) := by
    decide +kernel
  have sum223 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 49995 223) 223 = (334 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 49995 223) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 49995 223) (i + 128)) 95 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 49995 223) 128 95
      _ = _ := by rw [part0, part128]; decide
  rw [sum223]
  decide +kernel

theorem step11_68 :
    table11 49259 = groupedStep chi11 11 table11 49259 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 49259 221
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 49259 221) 128 = (235 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 49259 221) (i + 128)) 93 = (80 : ℤ) := by
    decide +kernel
  have sum221 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 49259 221) 221 = (315 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 49259 221) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 49259 221) (i + 128)) 93 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 49259 221) 128 93
      _ = _ := by rw [part0, part128]; decide
  rw [sum221]
  decide +kernel

theorem step11_69 :
    table11 48545 = groupedStep chi11 11 table11 48545 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 48545 220
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 48545 220) 128 = (249 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 48545 220) (i + 128)) 92 = (91 : ℤ) := by
    decide +kernel
  have sum220 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 48545 220) 220 = (340 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 48545 220) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 48545 220) (i + 128)) 92 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 48545 220) 128 92
      _ = _ := by rw [part0, part128]; decide
  rw [sum220]
  decide +kernel

theorem step11_70 :
    table11 47852 = groupedStep chi11 11 table11 47852 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 47852 218
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 47852 218) 128 = (272 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 47852 218) (i + 128)) 90 = (72 : ℤ) := by
    decide +kernel
  have sum218 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 47852 218) 218 = (344 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 47852 218) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 47852 218) (i + 128)) 90 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 47852 218) 128 90
      _ = _ := by rw [part0, part128]; decide
  rw [sum218]
  decide +kernel

theorem step11_71 :
    table11 47178 = groupedStep chi11 11 table11 47178 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 47178 217
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 47178 217) 128 = (257 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 47178 217) (i + 128)) 89 = (93 : ℤ) := by
    decide +kernel
  have sum217 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 47178 217) 217 = (350 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 47178 217) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 47178 217) (i + 128)) 89 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 47178 217) 128 89
      _ = _ := by rw [part0, part128]; decide
  rw [sum217]
  decide +kernel

theorem step11_72 :
    table11 46523 = groupedStep chi11 11 table11 46523 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 46523 215
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 46523 215) 128 = (185 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 46523 215) (i + 128)) 87 = (103 : ℤ) := by
    decide +kernel
  have sum215 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 46523 215) 215 = (288 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 46523 215) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 46523 215) (i + 128)) 87 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 46523 215) 128 87
      _ = _ := by rw [part0, part128]; decide
  rw [sum215]
  decide +kernel

theorem step11_73 :
    table11 45885 = groupedStep chi11 11 table11 45885 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 45885 214
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 45885 214) 128 = (234 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 45885 214) (i + 128)) 86 = (56 : ℤ) := by
    decide +kernel
  have sum214 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 45885 214) 214 = (290 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 45885 214) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 45885 214) (i + 128)) 86 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 45885 214) 128 86
      _ = _ := by rw [part0, part128]; decide
  rw [sum214]
  decide +kernel

theorem step11_74 :
    table11 45265 = groupedStep chi11 11 table11 45265 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 45265 212
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 45265 212) 128 = (206 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 45265 212) (i + 128)) 84 = (70 : ℤ) := by
    decide +kernel
  have sum212 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 45265 212) 212 = (276 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 45265 212) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 45265 212) (i + 128)) 84 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 45265 212) 128 84
      _ = _ := by rw [part0, part128]; decide
  rw [sum212]
  decide +kernel

theorem step11_75 :
    table11 44662 = groupedStep chi11 11 table11 44662 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 44662 211
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 44662 211) 128 = (216 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 44662 211) (i + 128)) 83 = (62 : ℤ) := by
    decide +kernel
  have sum211 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 44662 211) 211 = (278 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 44662 211) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 44662 211) (i + 128)) 83 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 44662 211) 128 83
      _ = _ := by rw [part0, part128]; decide
  rw [sum211]
  decide +kernel

theorem step11_76 :
    table11 44074 = groupedStep chi11 11 table11 44074 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 44074 209
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 44074 209) 128 = (171 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 44074 209) (i + 128)) 81 = (107 : ℤ) := by
    decide +kernel
  have sum209 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 44074 209) 209 = (278 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 44074 209) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 44074 209) (i + 128)) 81 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 44074 209) 128 81
      _ = _ := by rw [part0, part128]; decide
  rw [sum209]
  decide +kernel

theorem step11_78 :
    table11 42944 = groupedStep chi11 11 table11 42944 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 42944 207
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 42944 207) 128 = (223 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 42944 207) (i + 128)) 79 = (81 : ℤ) := by
    decide +kernel
  have sum207 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 42944 207) 207 = (304 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 42944 207) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 42944 207) (i + 128)) 79 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 42944 207) 128 79
      _ = _ := by rw [part0, part128]; decide
  rw [sum207]
  decide +kernel

theorem step11_79 :
    table11 42400 = groupedStep chi11 11 table11 42400 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 42400 205
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 42400 205) 128 = (216 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 42400 205) (i + 128)) 77 = (68 : ℤ) := by
    decide +kernel
  have sum205 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 42400 205) 205 = (284 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 42400 205) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 42400 205) (i + 128)) 77 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 42400 205) 128 77
      _ = _ := by rw [part0, part128]; decide
  rw [sum205]
  decide +kernel

theorem step11_80 :
    table11 41870 = groupedStep chi11 11 table11 41870 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 41870 204
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 41870 204) 128 = (270 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 41870 204) (i + 128)) 76 = (58 : ℤ) := by
    decide +kernel
  have sum204 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 41870 204) 204 = (328 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 41870 204) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 41870 204) (i + 128)) 76 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 41870 204) 128 76
      _ = _ := by rw [part0, part128]; decide
  rw [sum204]
  decide +kernel

theorem step11_81 :
    table11 41353 = groupedStep chi11 11 table11 41353 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 41353 203
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 41353 203) 128 = (224 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 41353 203) (i + 128)) 75 = (94 : ℤ) := by
    decide +kernel
  have sum203 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 41353 203) 203 = (318 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 41353 203) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 41353 203) (i + 128)) 75 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 41353 203) 128 75
      _ = _ := by rw [part0, part128]; decide
  rw [sum203]
  decide +kernel

theorem step11_82 :
    table11 40849 = groupedStep chi11 11 table11 40849 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 40849 202
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 40849 202) 128 = (237 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 40849 202) (i + 128)) 74 = (69 : ℤ) := by
    decide +kernel
  have sum202 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 40849 202) 202 = (306 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 40849 202) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 40849 202) (i + 128)) 74 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 40849 202) 128 74
      _ = _ := by rw [part0, part128]; decide
  rw [sum202]
  decide +kernel

theorem step11_83 :
    table11 40357 = groupedStep chi11 11 table11 40357 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 40357 200
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 40357 200) 128 = (186 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 40357 200) (i + 128)) 72 = (57 : ℤ) := by
    decide +kernel
  have sum200 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 40357 200) 200 = (243 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 40357 200) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 40357 200) (i + 128)) 72 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 40357 200) 128 72
      _ = _ := by rw [part0, part128]; decide
  rw [sum200]
  decide +kernel

theorem step11_84 :
    table11 39877 = groupedStep chi11 11 table11 39877 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 39877 199
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 39877 199) 128 = (184 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 39877 199) (i + 128)) 71 = (60 : ℤ) := by
    decide +kernel
  have sum199 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 39877 199) 199 = (244 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 39877 199) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 39877 199) (i + 128)) 71 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 39877 199) 128 71
      _ = _ := by rw [part0, part128]; decide
  rw [sum199]
  decide +kernel

theorem step11_85 :
    table11 39407 = groupedStep chi11 11 table11 39407 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 39407 198
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 39407 198) 128 = (198 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 39407 198) (i + 128)) 70 = (73 : ℤ) := by
    decide +kernel
  have sum198 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 39407 198) 198 = (271 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 39407 198) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 39407 198) (i + 128)) 70 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 39407 198) 128 70
      _ = _ := by rw [part0, part128]; decide
  rw [sum198]
  decide +kernel

theorem step11_86 :
    table11 38949 = groupedStep chi11 11 table11 38949 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 38949 197
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 38949 197) 128 = (202 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 38949 197) (i + 128)) 69 = (57 : ℤ) := by
    decide +kernel
  have sum197 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 38949 197) 197 = (259 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 38949 197) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 38949 197) (i + 128)) 69 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 38949 197) 128 69
      _ = _ := by rw [part0, part128]; decide
  rw [sum197]
  decide +kernel

theorem step11_87 :
    table11 38501 = groupedStep chi11 11 table11 38501 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 38501 196
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 38501 196) 128 = (147 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 38501 196) (i + 128)) 68 = (76 : ℤ) := by
    decide +kernel
  have sum196 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 38501 196) 196 = (223 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 38501 196) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 38501 196) (i + 128)) 68 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 38501 196) 128 68
      _ = _ := by rw [part0, part128]; decide
  rw [sum196]
  decide +kernel

theorem step11_89 :
    table11 37636 = groupedStep chi11 11 table11 37636 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 37636 194
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 37636 194) 128 = (231 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 37636 194) (i + 128)) 66 = (32 : ℤ) := by
    decide +kernel
  have sum194 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 37636 194) 194 = (263 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 37636 194) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 37636 194) (i + 128)) 66 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 37636 194) 128 66
      _ = _ := by rw [part0, part128]; decide
  rw [sum194]
  decide +kernel

theorem step11_90 :
    table11 37218 = groupedStep chi11 11 table11 37218 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 37218 192
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 37218 192) 128 = (206 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 37218 192) (i + 128)) 64 = (69 : ℤ) := by
    decide +kernel
  have sum192 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 37218 192) 192 = (275 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 37218 192) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 37218 192) (i + 128)) 64 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 37218 192) 128 64
      _ = _ := by rw [part0, part128]; decide
  rw [sum192]
  decide +kernel

theorem step11_91 :
    table11 36809 = groupedStep chi11 11 table11 36809 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 36809 191
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 36809 191) 128 = (188 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 36809 191) (i + 128)) 63 = (73 : ℤ) := by
    decide +kernel
  have sum191 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 36809 191) 191 = (261 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 36809 191) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 36809 191) (i + 128)) 63 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 36809 191) 128 63
      _ = _ := by rw [part0, part128]; decide
  rw [sum191]
  decide +kernel

theorem step11_92 :
    table11 36409 = groupedStep chi11 11 table11 36409 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 36409 190
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 36409 190) 128 = (166 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 36409 190) (i + 128)) 62 = (76 : ℤ) := by
    decide +kernel
  have sum190 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 36409 190) 190 = (242 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 36409 190) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 36409 190) (i + 128)) 62 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 36409 190) 128 62
      _ = _ := by rw [part0, part128]; decide
  rw [sum190]
  decide +kernel

theorem step11_93 :
    table11 36017 = groupedStep chi11 11 table11 36017 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 36017 189
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 36017 189) 128 = (194 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 36017 189) (i + 128)) 61 = (41 : ℤ) := by
    decide +kernel
  have sum189 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 36017 189) 189 = (235 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 36017 189) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 36017 189) (i + 128)) 61 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 36017 189) 128 61
      _ = _ := by rw [part0, part128]; decide
  rw [sum189]
  decide +kernel

theorem step11_94 :
    table11 35634 = groupedStep chi11 11 table11 35634 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 35634 188
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 35634 188) 128 = (199 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 35634 188) (i + 128)) 60 = (34 : ℤ) := by
    decide +kernel
  have sum188 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 35634 188) 188 = (233 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 35634 188) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 35634 188) (i + 128)) 60 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 35634 188) 128 60
      _ = _ := by rw [part0, part128]; decide
  rw [sum188]
  decide +kernel

theorem step11_95 :
    table11 35259 = groupedStep chi11 11 table11 35259 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 35259 187
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 35259 187) 128 = (160 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 35259 187) (i + 128)) 59 = (62 : ℤ) := by
    decide +kernel
  have sum187 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 35259 187) 187 = (222 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 35259 187) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 35259 187) (i + 128)) 59 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 35259 187) 128 59
      _ = _ := by rw [part0, part128]; decide
  rw [sum187]
  decide +kernel

theorem step11_96 :
    table11 34892 = groupedStep chi11 11 table11 34892 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 34892 186
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 34892 186) 128 = (171 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 34892 186) (i + 128)) 58 = (51 : ℤ) := by
    decide +kernel
  have sum186 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 34892 186) 186 = (222 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 34892 186) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 34892 186) (i + 128)) 58 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 34892 186) 128 58
      _ = _ := by rw [part0, part128]; decide
  rw [sum186]
  decide +kernel

theorem step11_97 :
    table11 34532 = groupedStep chi11 11 table11 34532 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 34532 185
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 34532 185) 128 = (141 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 34532 185) (i + 128)) 57 = (70 : ℤ) := by
    decide +kernel
  have sum185 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 34532 185) 185 = (211 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 34532 185) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 34532 185) (i + 128)) 57 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 34532 185) 128 57
      _ = _ := by rw [part0, part128]; decide
  rw [sum185]
  decide +kernel

theorem step11_98 :
    table11 34180 = groupedStep chi11 11 table11 34180 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 34180 184
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 34180 184) 128 = (158 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 34180 184) (i + 128)) 56 = (61 : ℤ) := by
    decide +kernel
  have sum184 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 34180 184) 184 = (219 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 34180 184) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 34180 184) (i + 128)) 56 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 34180 184) 128 56
      _ = _ := by rw [part0, part128]; decide
  rw [sum184]
  decide +kernel

theorem step11_100 :
    table11 33496 = groupedStep chi11 11 table11 33496 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 33496 183
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 33496 183) 128 = (118 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 33496 183) (i + 128)) 55 = (41 : ℤ) := by
    decide +kernel
  have sum183 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 33496 183) 183 = (159 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 33496 183) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 33496 183) (i + 128)) 55 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 33496 183) 128 55
      _ = _ := by rw [part0, part128]; decide
  rw [sum183]
  decide +kernel

theorem rows11B53 (i : ℕ) (hlo : 53 ≤ i) (hhi : i ≤ 100)
    (hs : chi11 i ≠ 0) :
    table11 (3349673 / i) = groupedStep chi11 11 table11 (3349673 / i) := by
  interval_cases i
  · exact step11_53
  · exact step11_54
  · exact (hs (by decide +kernel)).elim
  · exact step11_56
  · exact step11_57
  · exact step11_58
  · exact step11_59
  · exact step11_60
  · exact step11_61
  · exact step11_62
  · exact step11_63
  · exact step11_64
  · exact step11_65
  · exact (hs (by decide +kernel)).elim
  · exact step11_67
  · exact step11_68
  · exact step11_69
  · exact step11_70
  · exact step11_71
  · exact step11_72
  · exact step11_73
  · exact step11_74
  · exact step11_75
  · exact step11_76
  · exact (hs (by decide +kernel)).elim
  · exact step11_78
  · exact step11_79
  · exact step11_80
  · exact step11_81
  · exact step11_82
  · exact step11_83
  · exact step11_84
  · exact step11_85
  · exact step11_86
  · exact step11_87
  · exact (hs (by decide +kernel)).elim
  · exact step11_89
  · exact step11_90
  · exact step11_91
  · exact step11_92
  · exact step11_93
  · exact step11_94
  · exact step11_95
  · exact step11_96
  · exact step11_97
  · exact step11_98
  · exact (hs (by decide +kernel)).elim
  · exact step11_100


theorem step11_101 :
    table11 33165 = groupedStep chi11 11 table11 33165 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 33165 182
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 33165 182) 128 = (133 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 33165 182) (i + 128)) 54 = (33 : ℤ) := by
    decide +kernel
  have sum182 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 33165 182) 182 = (166 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 33165 182) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 33165 182) (i + 128)) 54 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 33165 182) 128 54
      _ = _ := by rw [part0, part128]; decide
  rw [sum182]
  decide +kernel

theorem step11_102 :
    table11 32839 = groupedStep chi11 11 table11 32839 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 32839 181
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 32839 181) 128 = (114 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 32839 181) (i + 128)) 53 = (52 : ℤ) := by
    decide +kernel
  have sum181 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 32839 181) 181 = (166 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 32839 181) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 32839 181) (i + 128)) 53 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 32839 181) 128 53
      _ = _ := by rw [part0, part128]; decide
  rw [sum181]
  decide +kernel

theorem step11_103 :
    table11 32521 = groupedStep chi11 11 table11 32521 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 32521 180
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 32521 180) 128 = (116 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 32521 180) (i + 128)) 52 = (71 : ℤ) := by
    decide +kernel
  have sum180 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 32521 180) 180 = (187 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 32521 180) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 32521 180) (i + 128)) 52 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 32521 180) 128 52
      _ = _ := by rw [part0, part128]; decide
  rw [sum180]
  decide +kernel

theorem step11_104 :
    table11 32208 = groupedStep chi11 11 table11 32208 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 32208 179
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 32208 179) 128 = (122 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 32208 179) (i + 128)) 51 = (48 : ℤ) := by
    decide +kernel
  have sum179 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 32208 179) 179 = (170 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 32208 179) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 32208 179) (i + 128)) 51 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 32208 179) 128 51
      _ = _ := by rw [part0, part128]; decide
  rw [sum179]
  decide +kernel

theorem step11_105 :
    table11 31901 = groupedStep chi11 11 table11 31901 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 31901 178
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 31901 178) 128 = (151 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 31901 178) (i + 128)) 50 = (20 : ℤ) := by
    decide +kernel
  have sum178 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 31901 178) 178 = (171 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 31901 178) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 31901 178) (i + 128)) 50 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 31901 178) 128 50
      _ = _ := by rw [part0, part128]; decide
  rw [sum178]
  decide +kernel

theorem step11_106 :
    table11 31600 = groupedStep chi11 11 table11 31600 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 31600 177
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 31600 177) 128 = (101 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 31600 177) (i + 128)) 49 = (59 : ℤ) := by
    decide +kernel
  have sum177 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 31600 177) 177 = (160 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 31600 177) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 31600 177) (i + 128)) 49 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 31600 177) 128 49
      _ = _ := by rw [part0, part128]; decide
  rw [sum177]
  decide +kernel

theorem step11_107 :
    table11 31305 = groupedStep chi11 11 table11 31305 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 31305 176
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 31305 176) 128 = (131 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 31305 176) (i + 128)) 48 = (37 : ℤ) := by
    decide +kernel
  have sum176 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 31305 176) 176 = (168 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 31305 176) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 31305 176) (i + 128)) 48 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 31305 176) 128 48
      _ = _ := by rw [part0, part128]; decide
  rw [sum176]
  decide +kernel

theorem step11_108 :
    table11 31015 = groupedStep chi11 11 table11 31015 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 31015 176
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 31015 176) 128 = (126 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 31015 176) (i + 128)) 48 = (40 : ℤ) := by
    decide +kernel
  have sum176 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 31015 176) 176 = (166 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 31015 176) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 31015 176) (i + 128)) 48 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 31015 176) 128 48
      _ = _ := by rw [part0, part128]; decide
  rw [sum176]
  decide +kernel

theorem step11_109 :
    table11 30730 = groupedStep chi11 11 table11 30730 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 30730 175
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 30730 175) 128 = (109 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 30730 175) (i + 128)) 47 = (56 : ℤ) := by
    decide +kernel
  have sum175 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 30730 175) 175 = (165 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 30730 175) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 30730 175) (i + 128)) 47 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 30730 175) 128 47
      _ = _ := by rw [part0, part128]; decide
  rw [sum175]
  decide +kernel

theorem step11_111 :
    table11 30177 = groupedStep chi11 11 table11 30177 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 30177 173
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 30177 173) 128 = (97 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 30177 173) (i + 128)) 45 = (65 : ℤ) := by
    decide +kernel
  have sum173 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 30177 173) 173 = (162 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 30177 173) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 30177 173) (i + 128)) 45 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 30177 173) 128 45
      _ = _ := by rw [part0, part128]; decide
  rw [sum173]
  decide +kernel

theorem step11_112 :
    table11 29907 = groupedStep chi11 11 table11 29907 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 29907 172
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 29907 172) 128 = (104 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 29907 172) (i + 128)) 44 = (47 : ℤ) := by
    decide +kernel
  have sum172 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 29907 172) 172 = (151 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 29907 172) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 29907 172) (i + 128)) 44 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 29907 172) 128 44
      _ = _ := by rw [part0, part128]; decide
  rw [sum172]
  decide +kernel

theorem step11_113 :
    table11 29643 = groupedStep chi11 11 table11 29643 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 29643 172
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 29643 172) 128 = (119 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 29643 172) (i + 128)) 44 = (34 : ℤ) := by
    decide +kernel
  have sum172 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 29643 172) 172 = (153 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 29643 172) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 29643 172) (i + 128)) 44 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 29643 172) 128 44
      _ = _ := by rw [part0, part128]; decide
  rw [sum172]
  decide +kernel

theorem step11_114 :
    table11 29383 = groupedStep chi11 11 table11 29383 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 29383 171
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 29383 171) 128 = (88 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 29383 171) (i + 128)) 43 = (32 : ℤ) := by
    decide +kernel
  have sum171 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 29383 171) 171 = (120 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 29383 171) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 29383 171) (i + 128)) 43 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 29383 171) 128 43
      _ = _ := by rw [part0, part128]; decide
  rw [sum171]
  decide +kernel

theorem step11_115 :
    table11 29127 = groupedStep chi11 11 table11 29127 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 29127 170
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 29127 170) 128 = (114 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 29127 170) (i + 128)) 42 = (12 : ℤ) := by
    decide +kernel
  have sum170 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 29127 170) 170 = (126 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 29127 170) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 29127 170) (i + 128)) 42 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 29127 170) 128 42
      _ = _ := by rw [part0, part128]; decide
  rw [sum170]
  decide +kernel

theorem step11_116 :
    table11 28876 = groupedStep chi11 11 table11 28876 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 28876 169
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 28876 169) 128 = (89 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 28876 169) (i + 128)) 41 = (36 : ℤ) := by
    decide +kernel
  have sum169 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 28876 169) 169 = (125 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 28876 169) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 28876 169) (i + 128)) 41 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 28876 169) 128 41
      _ = _ := by rw [part0, part128]; decide
  rw [sum169]
  decide +kernel

theorem step11_117 :
    table11 28629 = groupedStep chi11 11 table11 28629 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 28629 169
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 28629 169) 128 = (75 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 28629 169) (i + 128)) 41 = (42 : ℤ) := by
    decide +kernel
  have sum169 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 28629 169) 169 = (117 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 28629 169) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 28629 169) (i + 128)) 41 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 28629 169) 128 41
      _ = _ := by rw [part0, part128]; decide
  rw [sum169]
  decide +kernel

theorem step11_118 :
    table11 28387 = groupedStep chi11 11 table11 28387 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 28387 168
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 28387 168) 128 = (90 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 28387 168) (i + 128)) 40 = (61 : ℤ) := by
    decide +kernel
  have sum168 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 28387 168) 168 = (151 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 28387 168) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 28387 168) (i + 128)) 40 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 28387 168) 128 40
      _ = _ := by rw [part0, part128]; decide
  rw [sum168]
  decide +kernel

theorem step11_119 :
    table11 28148 = groupedStep chi11 11 table11 28148 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 28148 167
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 28148 167) 128 = (100 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 28148 167) (i + 128)) 39 = (44 : ℤ) := by
    decide +kernel
  have sum167 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 28148 167) 167 = (144 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 28148 167) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 28148 167) (i + 128)) 39 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 28148 167) 128 39
      _ = _ := by rw [part0, part128]; decide
  rw [sum167]
  decide +kernel

theorem step11_120 :
    table11 27913 = groupedStep chi11 11 table11 27913 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 27913 167
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 27913 167) 128 = (74 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 27913 167) (i + 128)) 39 = (36 : ℤ) := by
    decide +kernel
  have sum167 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 27913 167) 167 = (110 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 27913 167) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 27913 167) (i + 128)) 39 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 27913 167) 128 39
      _ = _ := by rw [part0, part128]; decide
  rw [sum167]
  decide +kernel

theorem step11_122 :
    table11 27456 = groupedStep chi11 11 table11 27456 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 27456 165
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 27456 165) 128 = (80 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 27456 165) (i + 128)) 37 = (26 : ℤ) := by
    decide +kernel
  have sum165 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 27456 165) 165 = (106 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 27456 165) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 27456 165) (i + 128)) 37 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 27456 165) 128 37
      _ = _ := by rw [part0, part128]; decide
  rw [sum165]
  decide +kernel

theorem step11_123 :
    table11 27233 = groupedStep chi11 11 table11 27233 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 27233 165
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 27233 165) 128 = (71 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 27233 165) (i + 128)) 37 = (39 : ℤ) := by
    decide +kernel
  have sum165 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 27233 165) 165 = (110 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 27233 165) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 27233 165) (i + 128)) 37 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 27233 165) 128 37
      _ = _ := by rw [part0, part128]; decide
  rw [sum165]
  decide +kernel

theorem step11_124 :
    table11 27013 = groupedStep chi11 11 table11 27013 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 27013 164
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 27013 164) 128 = (91 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 27013 164) (i + 128)) 36 = (33 : ℤ) := by
    decide +kernel
  have sum164 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 27013 164) 164 = (124 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 27013 164) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 27013 164) (i + 128)) 36 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 27013 164) 128 36
      _ = _ := by rw [part0, part128]; decide
  rw [sum164]
  decide +kernel

theorem step11_125 :
    table11 26797 = groupedStep chi11 11 table11 26797 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 26797 163
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 26797 163) 128 = (93 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 26797 163) (i + 128)) 35 = (34 : ℤ) := by
    decide +kernel
  have sum163 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 26797 163) 163 = (127 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 26797 163) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 26797 163) (i + 128)) 35 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 26797 163) 128 35
      _ = _ := by rw [part0, part128]; decide
  rw [sum163]
  decide +kernel

theorem step11_126 :
    table11 26584 = groupedStep chi11 11 table11 26584 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 26584 163
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 26584 163) 128 = (65 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 26584 163) (i + 128)) 35 = (49 : ℤ) := by
    decide +kernel
  have sum163 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 26584 163) 163 = (114 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 26584 163) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 26584 163) (i + 128)) 35 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 26584 163) 128 35
      _ = _ := by rw [part0, part128]; decide
  rw [sum163]
  decide +kernel

theorem step11_127 :
    table11 26375 = groupedStep chi11 11 table11 26375 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 26375 162
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 26375 162) 128 = (79 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 26375 162) (i + 128)) 34 = (31 : ℤ) := by
    decide +kernel
  have sum162 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 26375 162) 162 = (110 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 26375 162) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 26375 162) (i + 128)) 34 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 26375 162) 128 34
      _ = _ := by rw [part0, part128]; decide
  rw [sum162]
  decide +kernel

theorem step11_128 :
    table11 26169 = groupedStep chi11 11 table11 26169 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 26169 161
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 26169 161) 128 = (105 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 26169 161) (i + 128)) 33 = (23 : ℤ) := by
    decide +kernel
  have sum161 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 26169 161) 161 = (128 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 26169 161) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 26169 161) (i + 128)) 33 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 26169 161) 128 33
      _ = _ := by rw [part0, part128]; decide
  rw [sum161]
  decide +kernel

theorem step11_129 :
    table11 25966 = groupedStep chi11 11 table11 25966 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 25966 161
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 25966 161) 128 = (96 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 25966 161) (i + 128)) 33 = (34 : ℤ) := by
    decide +kernel
  have sum161 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 25966 161) 161 = (130 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 25966 161) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 25966 161) (i + 128)) 33 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 25966 161) 128 33
      _ = _ := by rw [part0, part128]; decide
  rw [sum161]
  decide +kernel

theorem step11_130 :
    table11 25766 = groupedStep chi11 11 table11 25766 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 25766 160
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 25766 160) 128 = (120 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 25766 160) (i + 128)) 32 = (22 : ℤ) := by
    decide +kernel
  have sum160 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 25766 160) 160 = (142 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 25766 160) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 25766 160) (i + 128)) 32 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 25766 160) 128 32
      _ = _ := by rw [part0, part128]; decide
  rw [sum160]
  decide +kernel

theorem step11_131 :
    table11 25570 = groupedStep chi11 11 table11 25570 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 25570 159
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 25570 159) 128 = (99 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 25570 159) (i + 128)) 31 = (33 : ℤ) := by
    decide +kernel
  have sum159 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 25570 159) 159 = (132 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 25570 159) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 25570 159) (i + 128)) 31 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 25570 159) 128 31
      _ = _ := by rw [part0, part128]; decide
  rw [sum159]
  decide +kernel

theorem step11_133 :
    table11 25185 = groupedStep chi11 11 table11 25185 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 25185 158
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 25185 158) 128 = (115 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 25185 158) (i + 128)) 30 = (35 : ℤ) := by
    decide +kernel
  have sum158 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 25185 158) 158 = (150 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 25185 158) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 25185 158) (i + 128)) 30 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 25185 158) 128 30
      _ = _ := by rw [part0, part128]; decide
  rw [sum158]
  decide +kernel

theorem step11_134 :
    table11 24997 = groupedStep chi11 11 table11 24997 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 24997 158
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 24997 158) 128 = (120 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 24997 158) (i + 128)) 30 = (25 : ℤ) := by
    decide +kernel
  have sum158 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 24997 158) 158 = (145 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 24997 158) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 24997 158) (i + 128)) 30 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 24997 158) 128 30
      _ = _ := by rw [part0, part128]; decide
  rw [sum158]
  decide +kernel

theorem step11_135 :
    table11 24812 = groupedStep chi11 11 table11 24812 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 24812 157
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 24812 157) 128 = (119 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 24812 157) (i + 128)) 29 = (18 : ℤ) := by
    decide +kernel
  have sum157 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 24812 157) 157 = (137 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 24812 157) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 24812 157) (i + 128)) 29 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 24812 157) 128 29
      _ = _ := by rw [part0, part128]; decide
  rw [sum157]
  decide +kernel

theorem step11_136 :
    table11 24629 = groupedStep chi11 11 table11 24629 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 24629 156
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 24629 156) 128 = (106 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 24629 156) (i + 128)) 28 = (20 : ℤ) := by
    decide +kernel
  have sum156 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 24629 156) 156 = (126 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 24629 156) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 24629 156) (i + 128)) 28 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 24629 156) 128 28
      _ = _ := by rw [part0, part128]; decide
  rw [sum156]
  decide +kernel

theorem step11_137 :
    table11 24450 = groupedStep chi11 11 table11 24450 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 24450 156
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 24450 156) 128 = (107 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 24450 156) (i + 128)) 28 = (31 : ℤ) := by
    decide +kernel
  have sum156 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 24450 156) 156 = (138 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 24450 156) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 24450 156) (i + 128)) 28 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 24450 156) 128 28
      _ = _ := by rw [part0, part128]; decide
  rw [sum156]
  decide +kernel

theorem step11_138 :
    table11 24272 = groupedStep chi11 11 table11 24272 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 24272 155
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 24272 155) 128 = (134 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 24272 155) (i + 128)) 27 = (16 : ℤ) := by
    decide +kernel
  have sum155 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 24272 155) 155 = (150 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 24272 155) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 24272 155) (i + 128)) 27 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 24272 155) 128 27
      _ = _ := by rw [part0, part128]; decide
  rw [sum155]
  decide +kernel

theorem step11_139 :
    table11 24098 = groupedStep chi11 11 table11 24098 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 24098 155
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 24098 155) 128 = (117 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 24098 155) (i + 128)) 27 = (29 : ℤ) := by
    decide +kernel
  have sum155 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 24098 155) 155 = (146 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 24098 155) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 24098 155) (i + 128)) 27 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 24098 155) 128 27
      _ = _ := by rw [part0, part128]; decide
  rw [sum155]
  decide +kernel

theorem step11_140 :
    table11 23926 = groupedStep chi11 11 table11 23926 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 23926 154
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 23926 154) 128 = (141 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 23926 154) (i + 128)) 26 = (24 : ℤ) := by
    decide +kernel
  have sum154 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 23926 154) 154 = (165 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 23926 154) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 23926 154) (i + 128)) 26 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 23926 154) 128 26
      _ = _ := by rw [part0, part128]; decide
  rw [sum154]
  decide +kernel

theorem step11_141 :
    table11 23756 = groupedStep chi11 11 table11 23756 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 23756 154
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 23756 154) 128 = (128 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 23756 154) (i + 128)) 26 = (29 : ℤ) := by
    decide +kernel
  have sum154 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 23756 154) 154 = (157 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 23756 154) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 23756 154) (i + 128)) 26 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 23756 154) 128 26
      _ = _ := by rw [part0, part128]; decide
  rw [sum154]
  decide +kernel

theorem step11_142 :
    table11 23589 = groupedStep chi11 11 table11 23589 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 23589 153
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 23589 153) 128 = (144 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 23589 153) (i + 128)) 25 = (11 : ℤ) := by
    decide +kernel
  have sum153 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 23589 153) 153 = (155 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 23589 153) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 23589 153) (i + 128)) 25 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 23589 153) 128 25
      _ = _ := by rw [part0, part128]; decide
  rw [sum153]
  decide +kernel

theorem step11_144 :
    table11 23261 = groupedStep chi11 11 table11 23261 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 23261 152
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 23261 152) 128 = (88 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 23261 152) (i + 128)) 24 = (19 : ℤ) := by
    decide +kernel
  have sum152 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 23261 152) 152 = (107 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 23261 152) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 23261 152) (i + 128)) 24 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 23261 152) 128 24
      _ = _ := by rw [part0, part128]; decide
  rw [sum152]
  decide +kernel

theorem step11_145 :
    table11 23101 = groupedStep chi11 11 table11 23101 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 23101 151
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 23101 151) 128 = (103 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 23101 151) (i + 128)) 23 = (22 : ℤ) := by
    decide +kernel
  have sum151 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 23101 151) 151 = (125 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 23101 151) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 23101 151) (i + 128)) 23 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 23101 151) 128 23
      _ = _ := by rw [part0, part128]; decide
  rw [sum151]
  decide +kernel

theorem step11_146 :
    table11 22942 = groupedStep chi11 11 table11 22942 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 22942 151
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 22942 151) 128 = (95 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 22942 151) (i + 128)) 23 = (18 : ℤ) := by
    decide +kernel
  have sum151 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 22942 151) 151 = (113 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 22942 151) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 22942 151) (i + 128)) 23 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 22942 151) 128 23
      _ = _ := by rw [part0, part128]; decide
  rw [sum151]
  decide +kernel

theorem step11_147 :
    table11 22786 = groupedStep chi11 11 table11 22786 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 22786 150
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 22786 150) 128 = (82 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 22786 150) (i + 128)) 22 = (23 : ℤ) := by
    decide +kernel
  have sum150 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 22786 150) 150 = (105 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 22786 150) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 22786 150) (i + 128)) 22 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 22786 150) 128 22
      _ = _ := by rw [part0, part128]; decide
  rw [sum150]
  decide +kernel

theorem step11_148 :
    table11 22632 = groupedStep chi11 11 table11 22632 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 22632 150
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 22632 150) 128 = (90 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 22632 150) (i + 128)) 22 = (25 : ℤ) := by
    decide +kernel
  have sum150 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 22632 150) 150 = (115 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 22632 150) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 22632 150) (i + 128)) 22 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 22632 150) 128 22
      _ = _ := by rw [part0, part128]; decide
  rw [sum150]
  decide +kernel

theorem rows11B101 (i : ℕ) (hlo : 101 ≤ i) (hhi : i ≤ 148)
    (hs : chi11 i ≠ 0) :
    table11 (3349673 / i) = groupedStep chi11 11 table11 (3349673 / i) := by
  interval_cases i
  · exact step11_101
  · exact step11_102
  · exact step11_103
  · exact step11_104
  · exact step11_105
  · exact step11_106
  · exact step11_107
  · exact step11_108
  · exact step11_109
  · exact (hs (by decide +kernel)).elim
  · exact step11_111
  · exact step11_112
  · exact step11_113
  · exact step11_114
  · exact step11_115
  · exact step11_116
  · exact step11_117
  · exact step11_118
  · exact step11_119
  · exact step11_120
  · exact (hs (by decide +kernel)).elim
  · exact step11_122
  · exact step11_123
  · exact step11_124
  · exact step11_125
  · exact step11_126
  · exact step11_127
  · exact step11_128
  · exact step11_129
  · exact step11_130
  · exact step11_131
  · exact (hs (by decide +kernel)).elim
  · exact step11_133
  · exact step11_134
  · exact step11_135
  · exact step11_136
  · exact step11_137
  · exact step11_138
  · exact step11_139
  · exact step11_140
  · exact step11_141
  · exact step11_142
  · exact (hs (by decide +kernel)).elim
  · exact step11_144
  · exact step11_145
  · exact step11_146
  · exact step11_147
  · exact step11_148


theorem step11_149 :
    table11 22481 = groupedStep chi11 11 table11 22481 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 22481 149
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 22481 149) 128 = (100 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 22481 149) (i + 128)) 21 = (16 : ℤ) := by
    decide +kernel
  have sum149 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 22481 149) 149 = (116 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 22481 149) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 22481 149) (i + 128)) 21 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 22481 149) 128 21
      _ = _ := by rw [part0, part128]; decide
  rw [sum149]
  decide +kernel

theorem step11_150 :
    table11 22331 = groupedStep chi11 11 table11 22331 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 22331 149
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 22331 149) 128 = (74 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 22331 149) (i + 128)) 21 = (29 : ℤ) := by
    decide +kernel
  have sum149 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 22331 149) 149 = (103 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 22331 149) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 22331 149) (i + 128)) 21 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 22331 149) 128 21
      _ = _ := by rw [part0, part128]; decide
  rw [sum149]
  decide +kernel

theorem step11_151 :
    table11 22183 = groupedStep chi11 11 table11 22183 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 22183 148
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 22183 148) 128 = (86 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 22183 148) (i + 128)) 20 = (17 : ℤ) := by
    decide +kernel
  have sum148 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 22183 148) 148 = (103 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 22183 148) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 22183 148) (i + 128)) 20 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 22183 148) 128 20
      _ = _ := by rw [part0, part128]; decide
  rw [sum148]
  decide +kernel

theorem step11_152 :
    table11 22037 = groupedStep chi11 11 table11 22037 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 22037 148
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 22037 148) 128 = (90 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 22037 148) (i + 128)) 20 = (8 : ℤ) := by
    decide +kernel
  have sum148 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 22037 148) 148 = (98 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 22037 148) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 22037 148) (i + 128)) 20 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 22037 148) 128 20
      _ = _ := by rw [part0, part128]; decide
  rw [sum148]
  decide +kernel

theorem step11_153 :
    table11 21893 = groupedStep chi11 11 table11 21893 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 21893 147
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 21893 147) 128 = (102 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 21893 147) (i + 128)) 19 = (11 : ℤ) := by
    decide +kernel
  have sum147 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 21893 147) 147 = (113 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 21893 147) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 21893 147) (i + 128)) 19 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 21893 147) 128 19
      _ = _ := by rw [part0, part128]; decide
  rw [sum147]
  decide +kernel

theorem step11_155 :
    table11 21610 = groupedStep chi11 11 table11 21610 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 21610 147
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 21610 147) 128 = (69 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 21610 147) (i + 128)) 19 = (31 : ℤ) := by
    decide +kernel
  have sum147 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 21610 147) 147 = (100 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 21610 147) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 21610 147) (i + 128)) 19 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 21610 147) 128 19
      _ = _ := by rw [part0, part128]; decide
  rw [sum147]
  decide +kernel

theorem step11_156 :
    table11 21472 = groupedStep chi11 11 table11 21472 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 21472 146
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 21472 146) 128 = (96 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 21472 146) (i + 128)) 18 = (14 : ℤ) := by
    decide +kernel
  have sum146 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 21472 146) 146 = (110 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 21472 146) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 21472 146) (i + 128)) 18 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 21472 146) 128 18
      _ = _ := by rw [part0, part128]; decide
  rw [sum146]
  decide +kernel

theorem step11_157 :
    table11 21335 = groupedStep chi11 11 table11 21335 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 21335 146
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 21335 146) 128 = (67 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 21335 146) (i + 128)) 18 = (27 : ℤ) := by
    decide +kernel
  have sum146 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 21335 146) 146 = (94 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 21335 146) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 21335 146) (i + 128)) 18 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 21335 146) 128 18
      _ = _ := by rw [part0, part128]; decide
  rw [sum146]
  decide +kernel

theorem step11_158 :
    table11 21200 = groupedStep chi11 11 table11 21200 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 21200 145
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 21200 145) 128 = (84 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 21200 145) (i + 128)) 17 = (21 : ℤ) := by
    decide +kernel
  have sum145 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 21200 145) 145 = (105 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 21200 145) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 21200 145) (i + 128)) 17 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 21200 145) 128 17
      _ = _ := by rw [part0, part128]; decide
  rw [sum145]
  decide +kernel

theorem step11_159 :
    table11 21067 = groupedStep chi11 11 table11 21067 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 21067 145
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 21067 145) 128 = (108 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 21067 145) (i + 128)) 17 = (6 : ℤ) := by
    decide +kernel
  have sum145 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 21067 145) 145 = (114 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 21067 145) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 21067 145) (i + 128)) 17 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 21067 145) 128 17
      _ = _ := by rw [part0, part128]; decide
  rw [sum145]
  decide +kernel

theorem step11_160 :
    table11 20935 = groupedStep chi11 11 table11 20935 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 20935 144
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 20935 144) 128 = (83 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 20935 144) (i + 128)) 16 = (21 : ℤ) := by
    decide +kernel
  have sum144 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 20935 144) 144 = (104 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 20935 144) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 20935 144) (i + 128)) 16 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 20935 144) 128 16
      _ = _ := by rw [part0, part128]; decide
  rw [sum144]
  decide +kernel

theorem step11_161 :
    table11 20805 = groupedStep chi11 11 table11 20805 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 20805 144
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 20805 144) 128 = (92 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 20805 144) (i + 128)) 16 = (12 : ℤ) := by
    decide +kernel
  have sum144 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 20805 144) 144 = (104 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 20805 144) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 20805 144) (i + 128)) 16 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 20805 144) 128 16
      _ = _ := by rw [part0, part128]; decide
  rw [sum144]
  decide +kernel

theorem step11_162 :
    table11 20676 = groupedStep chi11 11 table11 20676 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 20676 143
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 20676 143) 128 = (114 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 20676 143) (i + 128)) 15 = (-1 : ℤ) := by
    decide +kernel
  have sum143 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 20676 143) 143 = (113 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 20676 143) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 20676 143) (i + 128)) 15 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 20676 143) 128 15
      _ = _ := by rw [part0, part128]; decide
  rw [sum143]
  decide +kernel

theorem step11_163 :
    table11 20550 = groupedStep chi11 11 table11 20550 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 20550 143
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 20550 143) 128 = (114 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 20550 143) (i + 128)) 15 = (2 : ℤ) := by
    decide +kernel
  have sum143 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 20550 143) 143 = (116 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 20550 143) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 20550 143) (i + 128)) 15 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 20550 143) 128 15
      _ = _ := by rw [part0, part128]; decide
  rw [sum143]
  decide +kernel

theorem step11_164 :
    table11 20424 = groupedStep chi11 11 table11 20424 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 20424 142
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 20424 142) 128 = (123 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 20424 142) (i + 128)) 14 = (7 : ℤ) := by
    decide +kernel
  have sum142 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 20424 142) 142 = (130 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 20424 142) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 20424 142) (i + 128)) 14 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 20424 142) 128 14
      _ = _ := by rw [part0, part128]; decide
  rw [sum142]
  decide +kernel

theorem step11_166 :
    table11 20178 = groupedStep chi11 11 table11 20178 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 20178 142
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 20178 142) 128 = (55 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 20178 142) (i + 128)) 14 = (25 : ℤ) := by
    decide +kernel
  have sum142 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 20178 142) 142 = (80 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 20178 142) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 20178 142) (i + 128)) 14 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 20178 142) 128 14
      _ = _ := by rw [part0, part128]; decide
  rw [sum142]
  decide +kernel

theorem step11_167 :
    table11 20057 = groupedStep chi11 11 table11 20057 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 20057 141
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 20057 141) 128 = (60 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 20057 141) (i + 128)) 13 = (16 : ℤ) := by
    decide +kernel
  have sum141 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 20057 141) 141 = (76 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 20057 141) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 20057 141) (i + 128)) 13 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 20057 141) 128 13
      _ = _ := by rw [part0, part128]; decide
  rw [sum141]
  decide +kernel

theorem step11_168 :
    table11 19938 = groupedStep chi11 11 table11 19938 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 19938 141
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 19938 141) 128 = (73 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 19938 141) (i + 128)) 13 = (17 : ℤ) := by
    decide +kernel
  have sum141 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 19938 141) 141 = (90 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 19938 141) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 19938 141) (i + 128)) 13 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 19938 141) 128 13
      _ = _ := by rw [part0, part128]; decide
  rw [sum141]
  decide +kernel

theorem step11_169 :
    table11 19820 = groupedStep chi11 11 table11 19820 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 19820 140
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 19820 140) 128 = (66 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 19820 140) (i + 128)) 12 = (23 : ℤ) := by
    decide +kernel
  have sum140 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 19820 140) 140 = (89 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 19820 140) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 19820 140) (i + 128)) 12 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 19820 140) 128 12
      _ = _ := by rw [part0, part128]; decide
  rw [sum140]
  decide +kernel

theorem step11_170 :
    table11 19703 = groupedStep chi11 11 table11 19703 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 19703 140
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 19703 140) 128 = (106 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 19703 140) (i + 128)) 12 = (10 : ℤ) := by
    decide +kernel
  have sum140 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 19703 140) 140 = (116 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 19703 140) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 19703 140) (i + 128)) 12 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 19703 140) 128 12
      _ = _ := by rw [part0, part128]; decide
  rw [sum140]
  decide +kernel

theorem step11_171 :
    table11 19588 = groupedStep chi11 11 table11 19588 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 19588 139
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 19588 139) 128 = (93 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 19588 139) (i + 128)) 11 = (19 : ℤ) := by
    decide +kernel
  have sum139 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 19588 139) 139 = (112 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 19588 139) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 19588 139) (i + 128)) 11 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 19588 139) 128 11
      _ = _ := by rw [part0, part128]; decide
  rw [sum139]
  decide +kernel

theorem step11_172 :
    table11 19474 = groupedStep chi11 11 table11 19474 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 19474 139
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 19474 139) 128 = (98 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 19474 139) (i + 128)) 11 = (6 : ℤ) := by
    decide +kernel
  have sum139 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 19474 139) 139 = (104 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 19474 139) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 19474 139) (i + 128)) 11 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 19474 139) 128 11
      _ = _ := by rw [part0, part128]; decide
  rw [sum139]
  decide +kernel

theorem step11_173 :
    table11 19362 = groupedStep chi11 11 table11 19362 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 19362 139
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 19362 139) 128 = (72 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 19362 139) (i + 128)) 11 = (16 : ℤ) := by
    decide +kernel
  have sum139 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 19362 139) 139 = (88 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 19362 139) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 19362 139) (i + 128)) 11 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 19362 139) 128 11
      _ = _ := by rw [part0, part128]; decide
  rw [sum139]
  decide +kernel

theorem step11_174 :
    table11 19250 = groupedStep chi11 11 table11 19250 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 19250 138
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 19250 138) 128 = (71 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 19250 138) (i + 128)) 10 = (3 : ℤ) := by
    decide +kernel
  have sum138 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 19250 138) 138 = (74 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 19250 138) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 19250 138) (i + 128)) 10 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 19250 138) 128 10
      _ = _ := by rw [part0, part128]; decide
  rw [sum138]
  decide +kernel

theorem step11_175 :
    table11 19140 = groupedStep chi11 11 table11 19140 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 19140 138
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 19140 138) 128 = (84 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 19140 138) (i + 128)) 10 = (-8 : ℤ) := by
    decide +kernel
  have sum138 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 19140 138) 138 = (76 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 19140 138) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 19140 138) (i + 128)) 10 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 19140 138) 128 10
      _ = _ := by rw [part0, part128]; decide
  rw [sum138]
  decide +kernel

theorem step11_177 :
    table11 18924 = groupedStep chi11 11 table11 18924 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 18924 137
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 18924 137) 128 = (68 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 18924 137) (i + 128)) 9 = (10 : ℤ) := by
    decide +kernel
  have sum137 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 18924 137) 137 = (78 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 18924 137) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 18924 137) (i + 128)) 9 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 18924 137) 128 9
      _ = _ := by rw [part0, part128]; decide
  rw [sum137]
  decide +kernel

theorem step11_178 :
    table11 18818 = groupedStep chi11 11 table11 18818 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 18818 137
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 18818 137) 128 = (73 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 18818 137) (i + 128)) 9 = (13 : ℤ) := by
    decide +kernel
  have sum137 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 18818 137) 137 = (86 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 18818 137) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 18818 137) (i + 128)) 9 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 18818 137) 128 9
      _ = _ := by rw [part0, part128]; decide
  rw [sum137]
  decide +kernel

theorem step11_179 :
    table11 18713 = groupedStep chi11 11 table11 18713 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 18713 136
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 18713 136) 128 = (83 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 18713 136) (i + 128)) 8 = (15 : ℤ) := by
    decide +kernel
  have sum136 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 18713 136) 136 = (98 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 18713 136) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 18713 136) (i + 128)) 8 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 18713 136) 128 8
      _ = _ := by rw [part0, part128]; decide
  rw [sum136]
  decide +kernel

theorem step11_180 :
    table11 18609 = groupedStep chi11 11 table11 18609 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 18609 136
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 18609 136) 128 = (110 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 18609 136) (i + 128)) 8 = (6 : ℤ) := by
    decide +kernel
  have sum136 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 18609 136) 136 = (116 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 18609 136) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 18609 136) (i + 128)) 8 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 18609 136) 128 8
      _ = _ := by rw [part0, part128]; decide
  rw [sum136]
  decide +kernel

theorem step11_181 :
    table11 18506 = groupedStep chi11 11 table11 18506 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 18506 136
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 18506 136) 128 = (97 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 18506 136) (i + 128)) 8 = (13 : ℤ) := by
    decide +kernel
  have sum136 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 18506 136) 136 = (110 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 18506 136) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 18506 136) (i + 128)) 8 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 18506 136) 128 8
      _ = _ := by rw [part0, part128]; decide
  rw [sum136]
  decide +kernel

theorem step11_182 :
    table11 18404 = groupedStep chi11 11 table11 18404 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 18404 135
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 18404 135) 128 = (88 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 18404 135) (i + 128)) 7 = (13 : ℤ) := by
    decide +kernel
  have sum135 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 18404 135) 135 = (101 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 18404 135) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 18404 135) (i + 128)) 7 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 18404 135) 128 7
      _ = _ := by rw [part0, part128]; decide
  rw [sum135]
  decide +kernel

theorem step11_183 :
    table11 18304 = groupedStep chi11 11 table11 18304 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 18304 135
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 18304 135) 128 = (92 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 18304 135) (i + 128)) 7 = (8 : ℤ) := by
    decide +kernel
  have sum135 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 18304 135) 135 = (100 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 18304 135) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 18304 135) (i + 128)) 7 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 18304 135) 128 7
      _ = _ := by rw [part0, part128]; decide
  rw [sum135]
  decide +kernel

theorem step11_184 :
    table11 18204 = groupedStep chi11 11 table11 18204 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 18204 134
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 18204 134) 128 = (94 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 18204 134) (i + 128)) 6 = (4 : ℤ) := by
    decide +kernel
  have sum134 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 18204 134) 134 = (98 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 18204 134) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 18204 134) (i + 128)) 6 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 18204 134) 128 6
      _ = _ := by rw [part0, part128]; decide
  rw [sum134]
  decide +kernel

theorem step11_185 :
    table11 18106 = groupedStep chi11 11 table11 18106 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 18106 134
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 18106 134) 128 = (75 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 18106 134) (i + 128)) 6 = (11 : ℤ) := by
    decide +kernel
  have sum134 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 18106 134) 134 = (86 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 18106 134) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 18106 134) (i + 128)) 6 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 18106 134) 128 6
      _ = _ := by rw [part0, part128]; decide
  rw [sum134]
  decide +kernel

theorem step11_186 :
    table11 18008 = groupedStep chi11 11 table11 18008 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 18008 134
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 18008 134) 128 = (87 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 18008 134) (i + 128)) 6 = (4 : ℤ) := by
    decide +kernel
  have sum134 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 18008 134) 134 = (91 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 18008 134) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 18008 134) (i + 128)) 6 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 18008 134) 128 6
      _ = _ := by rw [part0, part128]; decide
  rw [sum134]
  decide +kernel

theorem step11_188 :
    table11 17817 = groupedStep chi11 11 table11 17817 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 17817 133
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 17817 133) 128 = (89 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 17817 133) (i + 128)) 5 = (-1 : ℤ) := by
    decide +kernel
  have sum133 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 17817 133) 133 = (88 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 17817 133) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 17817 133) (i + 128)) 5 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 17817 133) 128 5
      _ = _ := by rw [part0, part128]; decide
  rw [sum133]
  decide +kernel

theorem step11_189 :
    table11 17723 = groupedStep chi11 11 table11 17723 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 17723 133
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 17723 133) 128 = (94 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 17723 133) (i + 128)) 5 = (-12 : ℤ) := by
    decide +kernel
  have sum133 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 17723 133) 133 = (82 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 17723 133) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 17723 133) (i + 128)) 5 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 17723 133) 128 5
      _ = _ := by rw [part0, part128]; decide
  rw [sum133]
  decide +kernel

theorem step11_190 :
    table11 17629 = groupedStep chi11 11 table11 17629 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 17629 132
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 17629 132) 128 = (90 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 17629 132) (i + 128)) 4 = (-3 : ℤ) := by
    decide +kernel
  have sum132 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 17629 132) 132 = (87 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 17629 132) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 17629 132) (i + 128)) 4 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 17629 132) 128 4
      _ = _ := by rw [part0, part128]; decide
  rw [sum132]
  decide +kernel

theorem step11_191 :
    table11 17537 = groupedStep chi11 11 table11 17537 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 17537 132
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 17537 132) 128 = (87 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 17537 132) (i + 128)) 4 = (4 : ℤ) := by
    decide +kernel
  have sum132 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 17537 132) 132 = (91 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 17537 132) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 17537 132) (i + 128)) 4 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 17537 132) 128 4
      _ = _ := by rw [part0, part128]; decide
  rw [sum132]
  decide +kernel

theorem step11_192 :
    table11 17446 = groupedStep chi11 11 table11 17446 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 17446 132
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 17446 132) 128 = (66 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 17446 132) (i + 128)) 4 = (4 : ℤ) := by
    decide +kernel
  have sum132 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 17446 132) 132 = (70 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 17446 132) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 17446 132) (i + 128)) 4 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 17446 132) 128 4
      _ = _ := by rw [part0, part128]; decide
  rw [sum132]
  decide +kernel

theorem step11_193 :
    table11 17355 = groupedStep chi11 11 table11 17355 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 17355 131
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 17355 131) 128 = (51 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 17355 131) (i + 128)) 3 = (11 : ℤ) := by
    decide +kernel
  have sum131 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 17355 131) 131 = (62 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 17355 131) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 17355 131) (i + 128)) 3 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 17355 131) 128 3
      _ = _ := by rw [part0, part128]; decide
  rw [sum131]
  decide +kernel

theorem step11_194 :
    table11 17266 = groupedStep chi11 11 table11 17266 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 17266 131
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 17266 131) 128 = (55 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 17266 131) (i + 128)) 3 = (4 : ℤ) := by
    decide +kernel
  have sum131 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 17266 131) 131 = (59 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 17266 131) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 17266 131) (i + 128)) 3 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 17266 131) 128 3
      _ = _ := by rw [part0, part128]; decide
  rw [sum131]
  decide +kernel

theorem step11_195 :
    table11 17177 = groupedStep chi11 11 table11 17177 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 17177 131
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 17177 131) 128 = (54 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 17177 131) (i + 128)) 3 = (4 : ℤ) := by
    decide +kernel
  have sum131 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 17177 131) 131 = (58 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 17177 131) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 17177 131) (i + 128)) 3 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 17177 131) 128 3
      _ = _ := by rw [part0, part128]; decide
  rw [sum131]
  decide +kernel

theorem step11_196 :
    table11 17090 = groupedStep chi11 11 table11 17090 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 17090 130
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 17090 130) 128 = (58 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 17090 130) (i + 128)) 2 = (9 : ℤ) := by
    decide +kernel
  have sum130 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 17090 130) 130 = (67 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 17090 130) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 17090 130) (i + 128)) 2 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 17090 130) 128 2
      _ = _ := by rw [part0, part128]; decide
  rw [sum130]
  decide +kernel

theorem rows11B149 (i : ℕ) (hlo : 149 ≤ i) (hhi : i ≤ 196)
    (hs : chi11 i ≠ 0) :
    table11 (3349673 / i) = groupedStep chi11 11 table11 (3349673 / i) := by
  interval_cases i
  · exact step11_149
  · exact step11_150
  · exact step11_151
  · exact step11_152
  · exact step11_153
  · exact (hs (by decide +kernel)).elim
  · exact step11_155
  · exact step11_156
  · exact step11_157
  · exact step11_158
  · exact step11_159
  · exact step11_160
  · exact step11_161
  · exact step11_162
  · exact step11_163
  · exact step11_164
  · exact (hs (by decide +kernel)).elim
  · exact step11_166
  · exact step11_167
  · exact step11_168
  · exact step11_169
  · exact step11_170
  · exact step11_171
  · exact step11_172
  · exact step11_173
  · exact step11_174
  · exact step11_175
  · exact (hs (by decide +kernel)).elim
  · exact step11_177
  · exact step11_178
  · exact step11_179
  · exact step11_180
  · exact step11_181
  · exact step11_182
  · exact step11_183
  · exact step11_184
  · exact step11_185
  · exact step11_186
  · exact (hs (by decide +kernel)).elim
  · exact step11_188
  · exact step11_189
  · exact step11_190
  · exact step11_191
  · exact step11_192
  · exact step11_193
  · exact step11_194
  · exact step11_195
  · exact step11_196

theorem prefixRows11Through196 (i : ℕ) (hi : 0 < i) (hend : i ≤ 196)
    (hs : chi11 i ≠ 0) :
    table11 (3349673 / i) = groupedStep chi11 11 table11 (3349673 / i) := by
  by_cases hprev : i ≤ 4
  · exact prefixRows11Through4 i hi hprev hs
  by_cases h52 : i ≤ 52
  · exact rows11B5 i (by omega) h52 hs
  by_cases h100 : i ≤ 100
  · exact rows11B53 i (by omega) h100 hs
  by_cases h148 : i ≤ 148
  · exact rows11B101 i (by omega) h148 hs
  exact rows11B149 i (by omega) hend hs

end SunSum
