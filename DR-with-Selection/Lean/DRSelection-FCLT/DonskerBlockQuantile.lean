import DonskerBlockAmplification
import Mathlib.Data.Real.Sqrt

/-! Inverting the independent-block probability bound turns one quantile
bound on all sufficiently long sums into dyadic tails for each length. -/
open Filter
noncomputable section
namespace DRSelection.DonskerMultiplier

private theorem geom_bernoulli {x : ℝ} (h1 : x≤1) (q : ℕ) :
    (1-x)^q*(1+(q:ℝ)*x) ≤ 1 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ,Nat.cast_succ,mul_assoc]
    have kill : (1-x)*(1+((q:ℝ)+1)*x) ≤ 1+(q:ℝ)*x := by
      nlinarith [mul_nonneg (by positivity : 0≤(q:ℝ)+1) (sq_nonneg x)]
    exact (mul_le_mul_of_nonneg_left kill (pow_nonneg (sub_nonneg.mpr h1) _)).trans ih

theorem amplified_event_bound {p b : ℝ} (hp : 0≤p) (hp' : p≤1) (hb : 0≤b) (hb' : b≤1/2)
    {q : ℕ} (h : 1-(1-p*(1-b))^q ≤ 1/4) : (q:ℝ)*p ≤ 1 := by
  have h0 : 0 ≤ p*(1-b) := mul_nonneg hp (by linarith)
  have h1 : p*(1-b) ≤ 1 := (mul_le_mul_of_nonneg_left (by linarith : 1-b≤1) hp).trans (by simpa using hp')
  have bound := geom_bernoulli h1 q
  have hh : 3/4 ≤ (1-p*(1-b))^q := by linarith
  have mult := mul_le_mul_of_nonneg_right hh (show 0≤1+(q:ℝ)*(p*(1-b)) by positivity)
  have a := mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ 1-b by linarith) (show 0 ≤ (q:ℝ)*p by positivity)
  nlinarith

variable (T : ℕ → ℝ → ℝ)
  (mono : ∀ k, Antitone (T k)) (nonneg : ∀ k t, 0≤T k t) (one : ∀ k t, T k t≤1)
  (amp : ∀ k q t s, 0≤t → 0≤s →
    1-(1-T k (2*t+s)*(1-T k s))^q ≤ 2*T (q*k) t)

private theorem root_four_blocks (j J k : ℕ) :
    Real.sqrt (((4^j*J*k:ℕ):ℝ)) = (2:ℝ)^j*Real.sqrt (((J*k:ℕ):ℝ)) := by
  have eq : ((4:ℝ)^j) = ((2:ℝ)^j)^2 := by rw [←pow_mul, Nat.mul_comm, pow_mul]; norm_num
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [mul_assoc,Real.sqrt_mul (by positivity),eq,Real.sqrt_sq (by positivity)]

include mono nonneg one amp

/-- A single-block quantile at s and uniform terminal bounds from N
onwards give tails of order 4⁻ʲ. J may be enlarged for an initial k. -/
theorem sum_tail_dyadic_from_quantile {N k J : ℕ} (hJ : 0 < J) (hN : N ≤ J*k)
    {δ s : ℝ} (hd : 0 ≤ δ) (hs : 0≤s) (base : T k s ≤ 1/2)
    (long : ∀ h≥N, T h (δ*Real.sqrt h) ≤ 1/8) (j : ℕ) :
    T k ((2*(δ*Real.sqrt ((J*k:ℕ):ℝ))+s)*(2:ℝ)^j) ≤ (1/4:ℝ)^j := by
  let q := 4^j*J
  have hq : J ≤ q := by
    dsimp [q]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have terminal := long (q*k) (hN.trans (Nat.mul_le_mul_right _ hq))
  let t := δ*Real.sqrt ((q*k:ℕ):ℝ)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hh : 1-(1-T k (2*t+s)*(1-T k s))^q ≤ 1/4 :=
    (amp k q t s ht hs).trans (by dsimp [t]; linarith)
  have prob := amplified_event_bound (nonneg k _) (one k _) (nonneg k s) base hh
  have two : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
  have le : 2*t+s ≤ (2*(δ*Real.sqrt ((J*k:ℕ):ℝ))+s)*(2:ℝ)^j := by
    dsimp [t,q]
    rw [root_four_blocks]
    nlinarith [mul_le_mul_of_nonneg_left two hs]
  have h4 : (4:ℝ)^j ≤ (q:ℝ) := by
    dsimp [q]; push_cast
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hJ)
  apply (mono k le).trans
  rw [one_div,inv_pow,←one_div]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right h4 (nonneg _ _)).trans prob

/-- For lengths already in the Donsker tail, the threshold factor is the
universal constant three. -/
theorem sum_tail_dyadic_long {N k : ℕ} (hk : N ≤ k) {δ : ℝ} (hd : 0 ≤ δ)
    (long : ∀ h≥N, T h (δ*Real.sqrt h) ≤ 1/8) (j : ℕ) :
    T k (3*δ*Real.sqrt k*(2:ℝ)^j) ≤ (1/4:ℝ)^j := by
  have h := sum_tail_dyadic_from_quantile T mono nonneg one amp (J:=1) (by decide) (by simpa using hk)
    hd (s:=δ*Real.sqrt k) (by positivity) ((long k hk).trans (by norm_num)) long j
  convert h using 2
  simp
  ring

end DRSelection.DonskerMultiplier
