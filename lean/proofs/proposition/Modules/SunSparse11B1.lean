import SunSmall11
import SunData11
import SunSupported

namespace SunSum

theorem step11_1 :
    table11 3349673 = groupedStep chi11 11 table11 3349673 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 3349673 1830
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) 128 = (-1147 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) (i + 128)) 128 = (243 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) (i + 256)) 128 = (176 : ℤ) := by
    decide +kernel
  have part384 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) (i + 384)) 128 = (38 : ℤ) := by
    decide +kernel
  have part512 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) (i + 512)) 128 = (314 : ℤ) := by
    decide +kernel
  have part640 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) (i + 640)) 128 = (3 : ℤ) := by
    decide +kernel
  have part768 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) (i + 768)) 128 = (49 : ℤ) := by
    decide +kernel
  have part896 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) (i + 896)) 128 = (215 : ℤ) := by
    decide +kernel
  have part1024 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) (i + 1024)) 128 = (155 : ℤ) := by
    decide +kernel
  have part1152 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) (i + 1152)) 128 = (-14 : ℤ) := by
    decide +kernel
  have part1280 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) (i + 1280)) 128 = (232 : ℤ) := by
    decide +kernel
  have part1408 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) (i + 1408)) 128 = (68 : ℤ) := by
    decide +kernel
  have part1536 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) (i + 1536)) 128 = (120 : ℤ) := by
    decide +kernel
  have part1664 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) (i + 1664)) 128 = (128 : ℤ) := by
    decide +kernel
  have part1792 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) (i + 1792)) 38 = (6 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) 256 = (-904 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum384 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) 384 = (-728 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) 256 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) (i + 256)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) 256 128
      _ = _ := by rw [sum256, part256]; decide
  have sum512 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) 512 = (-690 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) 384 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) (i + 384)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) 384 128
      _ = _ := by rw [sum384, part384]; decide
  have sum640 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) 640 = (-376 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) 512 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) (i + 512)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) 512 128
      _ = _ := by rw [sum512, part512]; decide
  have sum768 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) 768 = (-373 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) 640 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) (i + 640)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) 640 128
      _ = _ := by rw [sum640, part640]; decide
  have sum896 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) 896 = (-324 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) 768 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) (i + 768)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) 768 128
      _ = _ := by rw [sum768, part768]; decide
  have sum1024 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) 1024 = (-109 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) 896 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) (i + 896)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) 896 128
      _ = _ := by rw [sum896, part896]; decide
  have sum1152 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) 1152 = (46 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) 1024 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) (i + 1024)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) 1024 128
      _ = _ := by rw [sum1024, part1024]; decide
  have sum1280 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) 1280 = (32 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) 1152 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) (i + 1152)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) 1152 128
      _ = _ := by rw [sum1152, part1152]; decide
  have sum1408 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) 1408 = (264 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) 1280 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) (i + 1280)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) 1280 128
      _ = _ := by rw [sum1280, part1280]; decide
  have sum1536 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) 1536 = (332 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) 1408 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) (i + 1408)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) 1408 128
      _ = _ := by rw [sum1408, part1408]; decide
  have sum1664 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) 1664 = (452 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) 1536 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) (i + 1536)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) 1536 128
      _ = _ := by rw [sum1536, part1536]; decide
  have sum1792 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) 1792 = (580 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) 1664 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) (i + 1664)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) 1664 128
      _ = _ := by rw [sum1664, part1664]; decide
  have sum1830 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) 1830 = (586 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) 1792 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) (i + 1792)) 38 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 3349673 1830) 1792 38
      _ = _ := by rw [sum1792, part1792]; decide
  rw [sum1830]
  decide +kernel

theorem step11_2 :
    table11 1674836 = groupedStep chi11 11 table11 1674836 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 1674836 1294
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 1674836 1294) 128 = (-877 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 1674836 1294) (i + 128)) 128 = (231 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 1674836 1294) (i + 256)) 128 = (227 : ℤ) := by
    decide +kernel
  have part384 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 1674836 1294) (i + 384)) 128 = (-68 : ℤ) := by
    decide +kernel
  have part512 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 1674836 1294) (i + 512)) 128 = (310 : ℤ) := by
    decide +kernel
  have part640 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 1674836 1294) (i + 640)) 128 = (-7 : ℤ) := by
    decide +kernel
  have part768 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 1674836 1294) (i + 768)) 128 = (70 : ℤ) := by
    decide +kernel
  have part896 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 1674836 1294) (i + 896)) 128 = (167 : ℤ) := by
    decide +kernel
  have part1024 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 1674836 1294) (i + 1024)) 128 = (114 : ℤ) := by
    decide +kernel
  have part1152 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 1674836 1294) (i + 1152)) 128 = (92 : ℤ) := by
    decide +kernel
  have part1280 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 1674836 1294) (i + 1280)) 14 = (34 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 1674836 1294) 256 = (-646 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 1674836 1294) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 1674836 1294) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 1674836 1294) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum384 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 1674836 1294) 384 = (-419 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 1674836 1294) 256 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 1674836 1294) (i + 256)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 1674836 1294) 256 128
      _ = _ := by rw [sum256, part256]; decide
  have sum512 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 1674836 1294) 512 = (-487 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 1674836 1294) 384 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 1674836 1294) (i + 384)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 1674836 1294) 384 128
      _ = _ := by rw [sum384, part384]; decide
  have sum640 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 1674836 1294) 640 = (-177 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 1674836 1294) 512 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 1674836 1294) (i + 512)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 1674836 1294) 512 128
      _ = _ := by rw [sum512, part512]; decide
  have sum768 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 1674836 1294) 768 = (-184 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 1674836 1294) 640 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 1674836 1294) (i + 640)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 1674836 1294) 640 128
      _ = _ := by rw [sum640, part640]; decide
  have sum896 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 1674836 1294) 896 = (-114 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 1674836 1294) 768 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 1674836 1294) (i + 768)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 1674836 1294) 768 128
      _ = _ := by rw [sum768, part768]; decide
  have sum1024 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 1674836 1294) 1024 = (53 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 1674836 1294) 896 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 1674836 1294) (i + 896)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 1674836 1294) 896 128
      _ = _ := by rw [sum896, part896]; decide
  have sum1152 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 1674836 1294) 1152 = (167 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 1674836 1294) 1024 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 1674836 1294) (i + 1024)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 1674836 1294) 1024 128
      _ = _ := by rw [sum1024, part1024]; decide
  have sum1280 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 1674836 1294) 1280 = (259 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 1674836 1294) 1152 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 1674836 1294) (i + 1152)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 1674836 1294) 1152 128
      _ = _ := by rw [sum1152, part1152]; decide
  have sum1294 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 1674836 1294) 1294 = (293 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 1674836 1294) 1280 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 1674836 1294) (i + 1280)) 14 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 1674836 1294) 1280 14
      _ = _ := by rw [sum1280, part1280]; decide
  rw [sum1294]
  decide +kernel

theorem step11_3 :
    table11 1116557 = groupedStep chi11 11 table11 1116557 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 1116557 1056
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 1116557 1056) 128 = (378 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 1116557 1056) (i + 128)) 128 = (135 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 1116557 1056) (i + 256)) 128 = (147 : ℤ) := by
    decide +kernel
  have part384 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 1116557 1056) (i + 384)) 128 = (-12 : ℤ) := by
    decide +kernel
  have part512 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 1116557 1056) (i + 512)) 128 = (182 : ℤ) := by
    decide +kernel
  have part640 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 1116557 1056) (i + 640)) 128 = (71 : ℤ) := by
    decide +kernel
  have part768 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 1116557 1056) (i + 768)) 128 = (67 : ℤ) := by
    decide +kernel
  have part896 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 1116557 1056) (i + 896)) 128 = (177 : ℤ) := by
    decide +kernel
  have part1024 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 1116557 1056) (i + 1024)) 32 = (35 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 1116557 1056) 256 = (513 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 1116557 1056) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 1116557 1056) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 1116557 1056) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum384 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 1116557 1056) 384 = (660 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 1116557 1056) 256 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 1116557 1056) (i + 256)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 1116557 1056) 256 128
      _ = _ := by rw [sum256, part256]; decide
  have sum512 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 1116557 1056) 512 = (648 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 1116557 1056) 384 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 1116557 1056) (i + 384)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 1116557 1056) 384 128
      _ = _ := by rw [sum384, part384]; decide
  have sum640 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 1116557 1056) 640 = (830 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 1116557 1056) 512 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 1116557 1056) (i + 512)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 1116557 1056) 512 128
      _ = _ := by rw [sum512, part512]; decide
  have sum768 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 1116557 1056) 768 = (901 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 1116557 1056) 640 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 1116557 1056) (i + 640)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 1116557 1056) 640 128
      _ = _ := by rw [sum640, part640]; decide
  have sum896 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 1116557 1056) 896 = (968 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 1116557 1056) 768 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 1116557 1056) (i + 768)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 1116557 1056) 768 128
      _ = _ := by rw [sum768, part768]; decide
  have sum1024 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 1116557 1056) 1024 = (1145 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 1116557 1056) 896 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 1116557 1056) (i + 896)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 1116557 1056) 896 128
      _ = _ := by rw [sum896, part896]; decide
  have sum1056 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 1116557 1056) 1056 = (1180 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 1116557 1056) 1024 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 1116557 1056) (i + 1024)) 32 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 1116557 1056) 1024 32
      _ = _ := by rw [sum1024, part1024]; decide
  rw [sum1056]
  decide +kernel

theorem step11_4 :
    table11 837418 = groupedStep chi11 11 table11 837418 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 837418 915
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 837418 915) 128 = (112 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 837418 915) (i + 128)) 128 = (135 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 837418 915) (i + 256)) 128 = (135 : ℤ) := by
    decide +kernel
  have part384 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 837418 915) (i + 384)) 128 = (104 : ℤ) := by
    decide +kernel
  have part512 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 837418 915) (i + 512)) 128 = (126 : ℤ) := by
    decide +kernel
  have part640 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 837418 915) (i + 640)) 128 = (111 : ℤ) := by
    decide +kernel
  have part768 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 837418 915) (i + 768)) 128 = (121 : ℤ) := by
    decide +kernel
  have part896 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 837418 915) (i + 896)) 19 = (30 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 837418 915) 256 = (247 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 837418 915) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 837418 915) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 837418 915) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum384 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 837418 915) 384 = (382 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 837418 915) 256 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 837418 915) (i + 256)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 837418 915) 256 128
      _ = _ := by rw [sum256, part256]; decide
  have sum512 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 837418 915) 512 = (486 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 837418 915) 384 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 837418 915) (i + 384)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 837418 915) 384 128
      _ = _ := by rw [sum384, part384]; decide
  have sum640 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 837418 915) 640 = (612 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 837418 915) 512 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 837418 915) (i + 512)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 837418 915) 512 128
      _ = _ := by rw [sum512, part512]; decide
  have sum768 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 837418 915) 768 = (723 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 837418 915) 640 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 837418 915) (i + 640)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 837418 915) 640 128
      _ = _ := by rw [sum640, part640]; decide
  have sum896 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 837418 915) 896 = (844 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 837418 915) 768 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 837418 915) (i + 768)) 128 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 837418 915) 768 128
      _ = _ := by rw [sum768, part768]; decide
  have sum915 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 837418 915) 915 = (874 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 837418 915) 896 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 837418 915) (i + 896)) 19 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 837418 915) 896 19
      _ = _ := by rw [sum896, part896]; decide
  rw [sum915]
  decide +kernel

theorem rows11B1 (i : ℕ) (hlo : 1 ≤ i) (hhi : i ≤ 4)
    (hs : chi11 i ≠ 0) :
    table11 (3349673 / i) = groupedStep chi11 11 table11 (3349673 / i) := by
  interval_cases i
  · exact step11_1
  · exact step11_2
  · exact step11_3
  · exact step11_4

theorem prefixRows11Through4 (i : ℕ) (hi : 0 < i) (hend : i ≤ 4)
    (hs : chi11 i ≠ 0) :
    table11 (3349673 / i) = groupedStep chi11 11 table11 (3349673 / i) := by
  exact rows11B1 i (by omega) hend hs

end SunSum
