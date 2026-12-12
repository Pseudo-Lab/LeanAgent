/-
Lean 4 port of 82 declarations selected from OpenAI miniF2F v1.
Copyright (c) 2021 OpenAI. Released under Apache 2.0, see ../LICENSE.
Original authors: Kunhao Zheng, Stanislas Polu, David Renshaw, OpenAI GPT-f.
-/
import Mathlib

open scoped BigOperators Real Nat Topology

theorem mathd_algebra_182
  (y : ℂ) :
  7 * (3 * y + 2) = 21 * y + 14 := by
  ring

theorem mathd_algebra_116
  (k x: ℝ)
  (h₀ : x = (13 - Real.sqrt 131) / 4)
  (h₁ : 2 * x^2 - 13 * x + k = 0) :
  k = 19/4 := by
  rw [h₀] at h₁
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 131)]

theorem mathd_algebra_462 :
  (1 / 2 + 1 / 3) * (1 / 2 - 1 / 3) = 5 / 36 := by
  norm_num

theorem amc12_2001_p9
  (f : ℝ → ℝ)
  (h₀ : ∀ x > 0, ∀ y > 0, f (x * y) = f x / y)
  (h₁ : f 500 = 3) : f 600 = 5 / 2 := by
  have h := h₀ 500 (by norm_num) (6 / 5) (by norm_num)
  norm_num [h₁] at h
  linarith

theorem mathd_numbertheory_48
  (b : ℕ)
  (h₀ : 0 < b)
  (h₁ : 3 * b^2 + 2 * b + 1 = 57) :
  b = 4 := by
  nlinarith

theorem mathd_algebra_48
  (q e : ℂ)
  (h₀ : q = 9 - 4 * Complex.I)
  (h₁ : e = -3 - 4 * Complex.I) : q - e = 12 := by
  rw [h₀, h₁]
  ring

theorem mathd_numbertheory_132 :
  2004 % 12 = 0 := by
  decide

theorem mathd_numbertheory_188 :
  Nat.gcd 180 168 = 12 := by
  decide

theorem mathd_algebra_422
  (x : ℝ)
  (σ : ℝ ≃ ℝ)
  (h₀ : ∀ x, σ.1 x = 5 * x - 12)
  (h₁ : σ.1 (x + 1) = σ.2 x) :
  x = 47 / 24 := by
  have h := congrArg σ h₁
  change σ (σ (x + 1)) = σ (σ.symm x) at h
  rw [σ.apply_symm_apply] at h
  change ∀ t, σ t = 5 * t - 12 at h₀
  simp only [h₀] at h
  linarith

theorem mathd_numbertheory_109
  (v : ℕ → ℕ)
  (h₀ : ∀ n, v n = 2 * n - 1) :
  (∑ k ∈ (Finset.erase (Finset.range 101) 0), v k) % 7 = 4 := by
  simp only [h₀]
  decide

theorem mathd_numbertheory_24 :
  (∑ k ∈ (Finset.erase (Finset.range 10) 0), 11^k) % 100 = 59 := by
  decide

theorem mathd_algebra_101
  (x : ℝ)
  (h₀ : x^2 - 5 * x - 4 ≤ 10) :
  x ≥ -2 ∧ x ≤ 7 := by
  constructor <;> nlinarith

theorem amc12_2000_p5
  (x p : ℝ)
  (h₀ : x < 2)
  (h₁ : abs (x - 2) = p) :
  x - p = 2 - 2 * p := by
  rw [abs_of_neg (by linarith)] at h₁
  linarith

theorem mathd_numbertheory_200 :
  139 % 11 = 7 := by
  decide

theorem mathd_algebra_140
  (a b c : ℝ)
  (h₀ : 0 < a ∧ 0 < b ∧ 0 < c)
  (h₁ : ∀ x, 24 * x^2 - 19 * x - 35 = (((a * x) - 5) * ((2 * (b * x)) + c))) :
  a * b - 3 * c = -9 := by
  nlinarith [h₁ 0, h₁ 1, h₁ (-1)]

theorem mathd_algebra_455
  (x : ℝ)
  (h₀ : 2 * (2 * (2 * (2 * x))) = 48) :
  x = 3 := by
  linarith

theorem mathd_numbertheory_45 :
  (Nat.gcd 6432 132) + 11 = 23 := by
  decide

theorem mathd_numbertheory_739 :
  (Nat.factorial 9) % 10 = 0 := by
  decide

theorem mathd_algebra_245
  (x : ℝ)
  (h₀ : x ≠ 0) :
  (4 / x)⁻¹ * ((3 * x^3) / x)^2 * ((1 / (2 * x))⁻¹)^3 = 18 * x^8 := by
  field_simp [h₀] <;> ring

theorem mathd_algebra_126
  (x y : ℝ)
  (h₀ : 2 * 3 = x - 9)
  (h₁ : 2 * (-5) = y + 1) :
  x = 15 ∧ y = -11 := by
  constructor <;> linarith

theorem amc12a_2008_p2
  (x : ℝ)
  (h₀ : x * (1 / 2 + 2 / 3) = 1) :
  x = 6 / 7 := by
  linarith

theorem mathd_algebra_35
  (p q : ℝ → ℝ)
  (h₀ : ∀ x, p x = 2 - x^2)
  (h₁ : ∀ x≠0, q x = 6 / x) :
  p (q 2) = -7 := by
  rw [h₀, h₁ 2 (by norm_num)]
  norm_num

theorem algebra_amgm_faxinrrp2msqrt2geq2mxm1div2x :
  ∀ x > 0, 2 - Real.sqrt 2 ≥ 2 - x - 1 / (2 * x) := by
  intro x hx
  have h : Real.sqrt 2 - x ≤ 1 / (2*x) := by
    apply (le_div_iff₀ (by positivity)).2
    nlinarith [sq_nonneg (2*x - Real.sqrt 2), Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  linarith

theorem amc12a_2021_p7
  (x : ℝ)
  (y : ℝ) :
  1 ≤ ((x * y) - 1)^2 + (x + y)^2 := by
  nlinarith [sq_nonneg (x*y), sq_nonneg x, sq_nonneg y]

theorem mathd_algebra_327
  (a : ℝ)
  (h₀ : 1 / 5 * abs (9 + 2 * a) < 1) :
  -7 < a ∧ a < -2 := by
  have h : |9 + 2*a| < 5 := by linarith
  obtain ⟨hl, hr⟩ := abs_lt.mp h
  constructor <;> linarith

theorem aime_1984_p15
  (x y z w : ℝ)
  (h₀ : (x^2 / (2^2 - 1)) + (y^2 / (2^2 - 3^2)) + (z^2 / (2^2 - 5^2)) + (w^2 / (2^2 - 7^2)) = 1)
  (h₁ : (x^2 / (4^2 - 1)) + (y^2 / (4^2 - 3^2)) + (z^2 / (4^2 - 5^2)) + (w^2 / (4^2 - 7^2)) = 1)
  (h₂ : (x^2 / (6^2 - 1)) + (y^2 / (6^2 - 3^2)) + (z^2 / (6^2 - 5^2)) + (w^2 / (6^2 - 7^2)) = 1)
  (h₃ : (x^2 / (8^2 - 1)) + (y^2 / (8^2 - 3^2)) + (z^2 / (8^2 - 5^2)) + (w^2 / (8^2 - 7^2)) = 1) :
  x^2 + y^2 + z^2 + w^2 = 36 := by
  norm_num at h₀ h₁ h₂ h₃
  linarith

theorem mathd_algebra_192
  (q e d : ℂ)
  (h₀ : q = 11 - (5 * Complex.I))
  (h₁ : e = 11 + (5 * Complex.I))
  (h₂ : d = 2 * Complex.I) :
  q * e * d = 292 * Complex.I := by
  rw [h₀,h₁,h₂]
  linear_combination (norm := ring) (-50 * Complex.I) * Complex.I_sq

theorem amc12b_2002_p6
  (a b : ℝ)
  (h₀ : a ≠ 0 ∧ b ≠ 0)
  (h₁ : ∀ x, x^2 + a * x + b = (x - a) * (x - b)) :
  a = 1 ∧ b = -2 := by
  have e₀ := h₁ 0
  have e₁ := h₁ 1
  have t : b * (a-1) = 0 := by nlinarith
  rcases mul_eq_zero.mp t with h | h
  · exact (h₀.2 h).elim
  · have ha : a = 1 := by linarith
    exact ⟨ha, by rw [ha] at e₀ e₁; linarith⟩

theorem mathd_numbertheory_102 :
  (2^8) % 5 = 1 := by
  decide

theorem mathd_numbertheory_81 :
  71 % 3 = 2 := by
  decide

theorem mathd_algebra_110
  (q e : ℂ)
  (h₀ : q = 2 - 2 * Complex.I)
  (h₁ : e = 5 + 5 * Complex.I) :
  q * e = 20 := by
  rw [h₀,h₁]
  linear_combination (norm := ring) (-10) * Complex.I_sq

theorem mathd_algebra_15
  (s : ℕ+ → ℕ+ → ℕ+)
  (h₀ : ∀ a b, s a b = a^(b:ℕ) + b^(a:ℕ)) :
  s 2 6 = 100 := by
  rw [h₀]
  rfl

theorem mathd_numbertheory_640 :
  (91145 + 91146 + 91147 + 91148) % 4 = 2 := by
  decide

theorem algebra_2rootsintpoly_am10tap11eqasqpam110
  (a : ℂ) :
  (a - 10) * (a + 11) = a^2 + a - 110 := by
  ring

theorem mathd_algebra_43
  (a b : ℝ)
  (f : ℝ → ℝ)
  (h₀ : ∀ x, f x = a * x + b)
  (h₁ : f 7 = 4)
  (h₂ : f 6 = 3) :
  f 3 = 0 := by
  simp only [h₀] at *
  linarith

theorem mathd_algebra_55
  (q p : ℝ)
  (h₀ : q = 2 - 4 + 6 - 8 + 10 - 12 + 14)
  (h₁ : p = 3 - 6 + 9 - 12 + 15 - 18 + 21) :
  q / p = 2 / 3 := by
  rw [h₀,h₁]
  norm_num

theorem algebra_sqineq_2at2pclta2c2p41pc
  (a c : ℝ) :
  2 * a * (2 + c) ≤ a^2 + c^2 + 4 * (1 + c) := by
  nlinarith [sq_nonneg (a-c-2)]

theorem mathd_algebra_214
  (a : ℝ)
  (f : ℝ → ℝ)
  (h₀ : ∀ x, f x = a * (x - 2)^2 + 3)
  (h₁ : f 4 = 4) :
  f 6 = 7 := by
  rw [h₀] at h₁ ⊢
  linarith

theorem mathd_algebra_96
  (x y z a : ℝ)
  (h₀ : 0 < x ∧ 0 < y ∧ 0 < z)
  (h₁ : Real.log x - Real.log y = a)
  (h₂ : Real.log y - Real.log z = 15)
  (h₃ : Real.log z - Real.log x = -7) :
  a = -8 := by
  linarith

theorem amc12_2001_p2
  (a b n : ℕ)
  (h₀ : 1 ≤ a ∧ a ≤ 9)
  (h₁ : 0 ≤ b ∧ b ≤ 9)
  (h₂ : n = 10 * a + b)
  (h₃ : n = a * b + a + b) :
  b = 9 := by
  have h : a * (b+1) = a * 10 := by nlinarith
  have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < a) h
  omega

theorem amc12a_2009_p2 :
  1 + (1 / (1 + (1 / (1 + 1)))) = (5:ℝ) / 3 := by
  norm_num

theorem mathd_algebra_59
  (b : ℝ)
  (h₀ : (4:ℝ)^b + 2^3 = 12) :
  b = 1 := by
  apply (Real.strictMono_rpow_of_base_gt_one (by norm_num : (1:ℝ) < 4)).injective
  simp
  linarith

theorem mathd_algebra_234
  (d : ℝ)
  (h₀ : 27 / 125 * d = 9 / 25) :
  3 / 5 * d^3 = 25 / 9 := by
  have : d = 5/3 := by linarith
  rw [this]
  norm_num

theorem mathd_numbertheory_136
  (n : ℕ)
  (h₀ : 123 * n + 17 = 39500) : n = 321 := by
  omega

theorem amc12_2000_p11
  (a b : ℝ)
  (h₀ : a ≠ 0 ∧ b ≠ 0)
  (h₁ : a * b = a - b) :
  a / b + b / a - a * b = 2 := by
  field_simp [h₀.1, h₀.2]
  linear_combination (norm := ring) -(a*b + a - b) * h₁

theorem amc12b_2003_p9
  (a b : ℝ)
  (f : ℝ → ℝ)
  (h₀ : ∀ x, f x = a * x + b)
  (h₁ : f 6 - f 2 = 12) :
  f 12 - f 2 = 30 := by
  simp only [h₀] at *
  linarith

theorem algebra_2complexrootspoly_xsqp49eqxp7itxpn7i
  (x : ℂ) :
  x^2 + 49 = (x + (7 * Complex.I)) * (x + (-7 * Complex.I)) := by
  linear_combination (norm := ring) (49:ℂ) * Complex.I_sq

theorem mathd_algebra_132
  (x : ℝ)
  (f g : ℝ → ℝ)
  (h₀ : ∀ x, f x = x + 2)
  (h₁ : ∀ x, g x = x^2)
  (h₂ : f (g x) = g (f x)) :
  x = - 1/2 := by
  simp only [h₀,h₁] at h₂
  nlinarith

theorem mathd_numbertheory_37 :
  (Nat.lcm 9999 100001) = 90900909 := by
  decide

theorem aime_1983_p9
  (x : ℝ)
  (h₀ : 0 < x ∧ x < Real.pi) :
  12 ≤ ((9 * (x^2 * (Real.sin x)^2)) + 4) / (x * Real.sin x) := by
  apply (le_div_iff₀ (mul_pos h₀.1 (Real.sin_pos_of_pos_of_lt_pi h₀.1 h₀.2))).2
  nlinarith [sq_nonneg (3*x*Real.sin x-2)]

theorem mathd_algebra_37
  (x y : ℝ)
  (h₀ : x + y = 7)
  (h₁ : 3 * x + y = 45) :
  x^2 - y^2 = 217 := by
  have hx : x = 19 := by linarith
  have hy : y = -12 := by linarith
  norm_num [hx,hy]

theorem mathd_numbertheory_301
  (j : ℕ+) :
  (3 * (7 * (j : ℕ) + 3)) % 7 = 2 := by
  omega

theorem algebra_sqineq_36azm9asqle36zsq
  (z a : ℝ) :
  36 * (a * z) - 9 * a^2 ≤ 36 * z^2 := by
  nlinarith [sq_nonneg (a-2*z)]

theorem mathd_algebra_104
  (x : ℝ)
  (h₀ : 125 / 8 = x / 12) :
  x = 375 / 2 := by
  linarith

theorem algebra_3rootspoly_amdtamctambeqnasqmbpctapcbtdpasqmbpctapcbta
  (b c d a : ℂ) :
  (a-d) * (a-c) * (a-b) = -(((a^2 - (b+c) * a) + c * b) * d) + (a^2 - (b+c) * a + c * b) * a := by
  ring

theorem mathd_algebra_190 :
  ((3:ℝ) / 8 + 7 / 8) / (4 / 5) = 25 / 16 := by
  norm_num

theorem mathd_numbertheory_101 :
  (17 * 18) % 4 = 2 := by
  decide

theorem algebra_sqineq_4bap1lt4bsqpap1sq
  (a b : ℝ) :
  4 * b * (a + 1) ≤ 4 * b^2 + (a + 1)^2 := by
  nlinarith [sq_nonneg (2*b-(a+1))]

theorem mathd_algebra_109
  (a b : ℝ)
  (h₀ : 3 * a + 2 * b = 12)
  (h₁ : a = 4) :
  b = 0 := by
  linarith

theorem mathd_algebra_11
  (a b : ℝ)
  (h₀ : a ≠ b)
  (h₁ : a ≠ 2*b)
  (h₂ : (4 * a + 3 * b) / (a - 2 * b) = 5) :
  (a + 11 * b) / (a - b) = 2 := by
  have h := (div_eq_iff (sub_ne_zero.mpr h₁)).mp h₂
  apply (div_eq_iff (sub_ne_zero.mpr h₀)).2
  linarith

theorem algebra_2rootspoly_apatapbeq2asqp2ab
  (a b : ℂ) :
  (a + a) * (a + b) = 2 * a^2 + 2 * (a * b) := by
  ring

theorem mathd_algebra_568
  (a : ℝ) :
  (a - 1) * (a + 1) * (a + 2) - (a - 2) * (a + 1) = a^3 + a^2 := by
  ring

theorem mathd_algebra_159
  (b : ℝ)
  (f : ℝ → ℝ)
  (h₀ : ∀ x, f x = 3 * x^4 - 7 * x^3 + 2 * x^2 - b * x + 1)
  (h₁ : f 1 = 1) :
  b = -2 := by
  rw [h₀] at h₁
  linarith

theorem mathd_algebra_323
  (σ : ℝ ≃ ℝ)
  (h : ∀ x, σ.1 x = x^3 - 8) :
  σ.2 (σ.1 (σ.2 19)) = 3 := by
  change σ.symm (σ (σ.symm 19)) = 3
  simp only [Equiv.symm_apply_apply]
  apply σ.injective
  rw [σ.apply_symm_apply]
  change ∀ t, σ t = t^3 - 8 at h
  norm_num [h]

theorem algebra_manipexpr_apbeq2cceqiacpbceqm2
  (a b c : ℂ)
  (h₀ : a + b = 2 * c)
  (h₁ : c = Complex.I) :
  a * c + b * c = -2 := by
  rw [← add_mul, h₀, h₁]
  linear_combination (norm := ring) 2 * Complex.I_sq

theorem mathd_algebra_89
  (b : ℝ)
  (h₀ : b ≠ 0) :
  (7 * b^3)^2 * (4 * b^2)^(-(3:ℤ)) = 49 / 64 := by
  norm_num [zpow_neg] <;> field_simp [h₀] <;> ring

theorem mathd_algebra_67
  (f g : ℝ → ℝ)
  (h₀ : ∀ x, f x = 5 * x + 3)
  (h₁ : ∀ x, g x = x^2 - 2) :
  g (f (-1)) = 2 := by
  rw [h₁,h₀]
  norm_num

theorem mathd_algebra_123
  (a b : ℕ+)
  (h₀ : a + b = 20)
  (h₁ : a = 3 * b) :
  a - b = 10 := by
  subst a
  have h : (3:ℕ) * (b:ℕ) + b = 20 := congrArg PNat.val h₀
  have hb : b = 5 := Subtype.ext (by change (b:ℕ) = 5; omega)
  subst b
  decide

theorem numbertheory_prmdvsneqnsqmodpeq0
  (n : ℤ)
  (p : ℕ)
  (h₀ : Nat.Prime p) :
  ↑p ∣ n ↔ (n^2) % p = 0 := by
  rw [← Int.dvd_iff_emod_eq_zero]
  exact ⟨fun h => dvd_pow h (by decide), fun h => ((Nat.prime_iff_prime_int.mp h₀).dvd_mul.mp (by simpa [pow_two] using h)).elim id id⟩

theorem induction_ineq_nsqlefactn
  (n : ℕ)
  (h₀ : 4 ≤ n) :
  n^2 ≤ n.factorial := by
  induction n, h₀ using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.factorial_succ]
    calc
      (n+1)^2 ≤ (n+1) * n^2 := by nlinarith
      _ ≤ (n+1) * n.factorial := Nat.mul_le_mul_left _ ih

theorem mathd_numbertheory_30 :
  (33818^2 + 33819^2 + 33820^2 + 33821^2 + 33822^2) % 17 = 0 := by
  decide

theorem mathd_algebra_267
  (x : ℝ)
  (h₀ : x ≠ 1)
  (h₁ : x ≠ -2)
  (h₂ : (x + 1) / (x - 1) = (x - 2) / (x + 2)) :
  x = 0 := by
  have e := (div_eq_div_iff (sub_ne_zero.mpr h₀) (show x+2 ≠ 0 by intro h; apply h₁; linarith)).mp h₂
  nlinarith

theorem mathd_numbertheory_961 :
  2003 % 11 = 1 := by
  decide

theorem algebra_manipexpr_2erprsqpesqeqnrpnesq
  (e r : ℂ) :
  2 * (e * r) + (e^2 + r^2) = (-r + (-e))^2 := by
  ring

theorem mathd_algebra_119
  (d e : ℝ)
  (h₀ : 2 * d = 17 * e - 8)
  (h₁ : 2 * e = d - 9) :
  e = 2 := by
  linarith

theorem numbertheory_2dvd4expn
  (n : ℕ)
  (h₀ : n ≠ 0) :
  2 ∣ 4^n := by
  exact dvd_pow (by decide : 2 ∣ 4) h₀

theorem mathd_algebra_251
  (x : ℝ)
  (h₀ : x ≠ 0)
  (h₁ : 3 + 1 / x = 7 / x) :
  x = 2 := by
  field_simp [h₀] at h₁
  linarith

theorem mathd_numbertheory_84 :
  Int.floor ((9:ℝ) / 160 * 100) = 5 := by
  norm_num

theorem mathd_algebra_181
  (n : ℝ)
  (h₀ : n ≠ 3)
  (h₁ : (n + 5) / (n - 3) = 2) : n = 11 := by
  have h := (div_eq_iff (sub_ne_zero.mpr h₀)).mp h₁
  linarith

theorem algebra_sqineq_2unitcircatblt1
  (a b : ℝ)
  (h₀ : a^2 + b^2 = 2) :
  a * b ≤ 1 := by
  nlinarith [sq_nonneg (a-b)]

theorem mathd_algebra_51
  (a b : ℝ)
  (h₀ : 0 < a ∧ 0 < b)
  (h₁ : a + b = 35)
  (h₂ : a = (2/5) * b) :
  b - a = 15 := by
  linarith

theorem mathd_algebra_10 :
  abs ((120:ℝ) / 100 * 30 - 130 / 100 * 20) = 10 := by
  norm_num
