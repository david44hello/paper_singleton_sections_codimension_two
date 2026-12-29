-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

/-!
# Section 4: Tree induction, budget bounds, and root contradiction (k = 3, s = 3.367)

Exact real-number formalization of every algebraic, numerical, and finite-tree induction theorem
in Section 4 of the companion singleton-rectangle paper (`rootrefine:section`, §§4.2–4.6):
- Constants `s = 3.367`, `μ = 0.367`, `ρ = 0.133`, `t₀ = 0.032`, `M = 0.234`, `P = 3.734`,
  `k₀ = 1.111134`, `σ = 0.095921`, `γ = 0.8414`, `A₀ = 0.40995`, `C_* = 0.0477528`.
- §4.2–4.3: Budget consequences (`d + 2j < 0.0377`, `w < 0.0114`, `e < 0.0386`, `v - w > 0.4773`,
  `V ≤ 0.032`, `L < 0.224`), `rootrefine:extra` (4.3), `rootrefine:radius` (4.4),
  `rootrefine:star` (4.6).
- §4.5: Lower bound `rootrefine:phi` (4.8), upper bounds `rootrefine:G` (4.9), and the
  **17,000-edge finite-tree strict-increase contradiction** proving `Φ ≤ 0` at the root.
- §4.6: Exclusion of `a > v`, and the **root two-grid contradiction** `.080815 ≤ 1.67 C_* < .07975`.
-/

@[expose] public noncomputable section

namespace SingletonRect.Sec4

def s4 : ℝ := 3.367
def mu4 : ℝ := s4 - 3
def rho4 : ℝ := 3.5 - s4
def t04 : ℝ := 13.5 - 4 * s4
def M4 : ℝ := 2 * s4 - 6.5
def P4 : ℝ := 2 * s4 - 3
def k04 : ℝ := s4 / 2 - 2 + (3 * s4 - 4) * M4
def omega4 : ℝ := P4 / (3 * s4 - 3)
def sigma4 : ℝ := -11 * s4 ^ 2 + 48.5 * s4 - 38.5
def gamma4 : ℝ := 0.8414
def A04 : ℝ := 0.40995
def Cstar4 : ℝ := sigma4 + 0.537 * gamma4 - 0.5
def eps4 : ℝ := 0.00001

/-- Node parameters for one node of the finite tree in Section 4 (§§4.2–4.5). -/
structure NodeData where
  d : ℝ
  b : ℝ
  j : ℝ
  w : ℝ
  e : ℝ
  u : ℝ
  X : ℝ
  Y : ℝ
  m : ℝ
  H : ℝ
  Rcal : ℝ
  Dv : ℝ
  Dq : ℝ
  Δi : ℝ
  ci : ℝ
  di_is_v : Bool
  z : ℝ
  hd : 0 ≤ d
  hb : 0 ≤ b
  hj : 0 ≤ j
  hw : 0 ≤ w
  he : 0 ≤ e
  hu : 0 ≤ u
  hX : 0 ≤ X
  hY : 0 ≤ Y
  hm0 : 0 ≤ m
  hmY : m ≤ Y
  hH : 0 ≤ H
  hH_eq : H = u + 2 * X - 2 * Y - 2 * w
  hRcal : 0 ≤ Rcal
  hci : 0 ≤ ci
  hDvDq : Dv - Dq = (3 * s4 - 3) * (Rcal - 4 * e / 3)
  hΔi_pos : 0 ≤ Δi
  hDi_min : Δi + k04 * ci = min Dv Dq
  hDi_choice : if di_is_v then Dv ≤ Dq else Dq ≤ Dv
  hTq_sum : d + 8 * j + 3 * b + w + e + u + H ≤ 2 * t04
  hbudget :
    8.468 * w + 2.5505 * d + 28.037 * j + 9.468 * b + (2 * P4 / 3) * e + P4 * H +
      X + max (Y - X) 0 - (4 - s4) * (Y - X) + ((1 - omega4) * Dv + omega4 * Dq) ≤ sigma4
  hΔi_charge :
    Δi ≥ mu4 * max (m - X) 0 +
      max (3 * m - 2 * X - max (m - X) 0) 0 +
      (s4 - 1) * (2 * (Y - m) + ((Y - m) + max (m - X) 0)) +
      s4 * mu4 * ci
  hΔi_charge_zero :
    Δi ≥ mu4 * max (m - X) 0 +
      max (3 * m - 2 * X - max (m - X) 0) 0 +
      (s4 - 1) * (2 * (Y - m) + ((Y - m) + max (m - X) 0))

namespace NodeData

def l (N : NodeData) : ℝ := N.Y - N.m
def V (N : NodeData) : ℝ := max (N.Y - N.X) 0
def ell (N : NodeData) : ℝ := N.X + N.m
def L (N : NodeData) : ℝ := N.X + N.Y
def B (N : NodeData) : ℝ := N.l + max (N.m - N.X) 0
def S (N : NodeData) : ℝ := mu4 * max (N.m - N.X) 0
def E1 (N : NodeData) : ℝ := max (3 * N.m - 2 * N.X - max (N.m - N.X) 0) 0
def W (N : NodeData) : ℝ := max (2 * N.m - N.X) 0
def Qcal (N : NodeData) : ℝ := N.m + N.w + 2 * N.e + N.u - N.Rcal
def Dbar (N : NodeData) : ℝ := (1 - omega4) * N.Dv + omega4 * N.Dq
def Bi (N : NodeData) : ℝ :=
  if N.di_is_v then 2 * (N.Dq - N.Dv) / (3 * s4 - 3) else (N.Dv - N.Dq) / (3 * s4 - 3)
def Zb (N : NodeData) : ℝ :=
  0.537 + N.V + 4 * N.w + 1.5 * N.d + 11 * N.j + 4 * N.b + 2 * N.H + 4 * N.e / 3 +
    N.Bi + 1.202 * N.ci
def Δstar (N : NodeData) : ℝ := N.Δi - N.S - N.E1 - 1.5256 * (2 * N.l + N.B)
/-- `v = X + β - w = X + (1 - d)/2 + j - w` from §4.1–4.2. -/
def v (N : NodeData) : ℝ := N.X + (1 - N.d) / 2 + N.j - N.w
def Phi (N : NodeData) : ℝ := N.v - N.ell / 3 - N.Δstar - gamma4 * N.Zb + 0.32 * N.W

end NodeData

set_option maxHeartbeats 2000000

private theorem sec4_V_nonneg (N : NodeData) : 0 ≤ N.V := by
  exact le_max_right _ _

private theorem sec4_YX_le_V (N : NodeData) : N.Y - N.X ≤ N.V := by
  exact le_max_left _ _

private theorem sec4_l_nonneg (N : NodeData) : 0 ≤ N.l := by
  exact sub_nonneg.mpr N.hmY

private theorem sec4_W_nonneg (N : NodeData) : 0 ≤ N.W := by
  exact le_max_right _ _

private theorem sec4_E1_nonneg (N : NodeData) : 0 ≤ N.E1 := by
  exact le_max_right _ _

private theorem sec4_V_le_B (N : NodeData) : N.V ≤ N.B := by
  unfold NodeData.V NodeData.B NodeData.l
  apply max_le
  · linarith only [le_max_left (N.m - N.X) (0 : ℝ)]
  · linarith only [N.hmY, le_max_right (N.m - N.X) (0 : ℝ)]

private theorem sec4_S_lower (N : NodeData) :
    mu4 * (N.V - N.l) ≤ N.S := by
  have h := sec4_V_le_B N
  unfold NodeData.B at h
  unfold NodeData.S
  norm_num [mu4, s4]
  linarith only [h]

private theorem sec4_V_shift (N : NodeData) :
    N.V ≤ N.Y - N.X + N.w + N.H / 2 := by
  unfold NodeData.V
  apply max_le
  · linarith only [N.hw, N.hH]
  · linarith only [N.hH_eq, N.hu]

private theorem sec4_ell_upper (N : NodeData) :
    N.ell ≤ 2 * N.X + N.V - N.l := by
  unfold NodeData.ell NodeData.l
  linarith only [sec4_YX_le_V N]

private theorem sec4_W_upper (N : NodeData) :
    N.W ≤ N.X + 2 * N.V := by
  unfold NodeData.W
  apply max_le
  · linarith only [N.hmY, sec4_YX_le_V N]
  · linarith only [N.hX, sec4_V_nonneg N]

private theorem sec4_W_lower (N : NodeData) :
    N.X + 2 * N.V - 2 * N.w - N.H - 2 * N.l ≤ N.W := by
  have h : 2 * N.m - N.X ≤ N.W := le_max_left _ _
  unfold NodeData.l
  linarith only [h, sec4_V_shift N]

private theorem sec4_E1_lower (N : NodeData) :
    0.65 * (N.X + 2 * N.V - 3 * N.w - 1.5 * N.H - 3 * N.l) ≤ N.E1 := by
  have hm : max (N.m - N.X) 0 ≤ N.V := by
    apply max_le
    · linarith only [N.hmY, sec4_YX_le_V N]
    · exact sec4_V_nonneg N
  have he : 3 * N.m - 2 * N.X - max (N.m - N.X) 0 ≤ N.E1 :=
    le_max_left _ _
  unfold NodeData.l
  norm_num
  linarith only [hm, he, sec4_V_shift N, sec4_E1_nonneg N]

private theorem sec4_weighted_min (N : NodeData) :
    0 ≤ N.Bi ∧ N.Δi + k04 * N.ci + gamma4 * N.Bi ≤ N.Dbar := by
  have hw : omega4 = (3734 : ℝ) / 7101 := by
    norm_num [omega4, P4, s4]
  have hdiv (x : ℝ) : x / (3 * s4 - 3) = x * (1000 / 7101) := by
    rw [div_eq_mul_inv]
    rw [show (3 * s4 - 3)⁻¹ = (1000 : ℝ) / 7101 by norm_num [s4]]
  have h := N.hDi_choice
  rw [N.hDi_min]
  simp only [NodeData.Bi, NodeData.Dbar, hw, hdiv]
  by_cases hv : N.di_is_v = true
  · rw [if_pos hv] at h ⊢
    rw [min_eq_left h]
    norm_num [gamma4]
    constructor <;> linarith only [h]
  · rw [if_neg hv] at h ⊢
    rw [min_eq_right h]
    norm_num [gamma4]
    constructor <;> linarith only [h]

private theorem sec4_Dbar_lower (N : NodeData) :
    N.Δi + gamma4 * (N.Bi + 1.202 * N.ci) ≤ N.Dbar := by
  have h := (sec4_weighted_min N).2
  norm_num [k04, M4, s4, gamma4] at h ⊢
  linarith only [h, N.hci]

private theorem sec4_angular_budget (N : NodeData) :
    8.468 * N.w + 2.5505 * N.d + 28.037 * N.j + 9.468 * N.b +
      (2 * P4 / 3) * N.e + P4 * N.H + N.X + 0.367 * N.V + N.Dbar ≤ sigma4 := by
  have h := N.hbudget
  change 8.468 * N.w + 2.5505 * N.d + 28.037 * N.j + 9.468 * N.b +
    (2 * P4 / 3) * N.e + P4 * N.H + N.X + N.V -
    (4 - s4) * (N.Y - N.X) + N.Dbar ≤ sigma4 at h
  norm_num [P4, s4] at h ⊢
  linarith only [h, sec4_YX_le_V N]

private theorem sec4_delta_lower (N : NodeData) :
    2.734 * N.V + s4 * mu4 * N.ci ≤ N.Δi := by
  have h : N.S + N.E1 + (s4 - 1) * (2 * N.l + N.B) +
      s4 * mu4 * N.ci ≤ N.Δi := N.hΔi_charge
  have hs := sec4_S_lower N
  norm_num [mu4, s4] at h hs ⊢
  linarith only [h, hs, sec4_V_le_B N, sec4_l_nonneg N, sec4_E1_nonneg N]

private theorem sec4_full_budget (N : NodeData) :
    8.468 * N.w + 2.5505 * N.d + 28.037 * N.j + 9.468 * N.b +
      (2 * P4 / 3) * N.e + P4 * N.H + N.X + 3.101 * N.V +
      (k04 + s4 * mu4) * N.ci ≤ sigma4 := by
  have hb := sec4_angular_budget N
  have hd := sec4_delta_lower N
  obtain ⟨hbi, hbar⟩ := sec4_weighted_min N
  norm_num [P4, k04, M4, mu4, s4, gamma4] at hb hd hbar ⊢
  linarith only [hb, hd, hbi, hbar]

private theorem sec4_Zb_lower (N : NodeData) :
    0.537 ≤ N.Zb := by
  have hbi := (sec4_weighted_min N).1
  unfold NodeData.Zb
  norm_num
  linarith only [hbi, sec4_V_nonneg N, N.hw, N.hd, N.hj, N.hb, N.hH, N.he, N.hci]

private theorem sec4_delta_star_nonneg (N : NodeData) :
    0 ≤ N.Δstar := by
  have h : N.S + N.E1 + (s4 - 1) * (2 * N.l + N.B) ≤ N.Δi :=
    N.hΔi_charge_zero
  unfold NodeData.Δstar
  norm_num [s4] at h ⊢
  linarith only [h, sec4_l_nonneg N, sec4_V_le_B N, sec4_V_nonneg N]

/-- **Theorem 4.2a (§4.2–4.3, Budget & Extra Bound `(4.3)`).**
For any `NodeData`, the angular expression is at least `X + μ V`, `(4.3)` holds:
`(k₀ + s μ) c_i + 8.468 w + 2.5505 d + 3.101 V ≤ σ`, and `d + 2j < 0.0377`, `w < 0.0114`,
`e < 0.0386`, `V ≤ 0.032`, `c_i < 0.0409`, `v - w > 0.4773`, `W < 0.160`. -/
theorem sec4_budget_and_extra (N : NodeData) :
    (k04 + s4 * mu4) * N.ci + 8.468 * N.w + 2.5505 * N.d + 3.101 * N.V ≤ sigma4 ∧
    N.d + 2 * N.j < 0.0377 ∧
    N.w < 0.0114 ∧
    N.e < 0.0386 ∧
    N.V ≤ 0.032 ∧
    N.ci < 0.0409 ∧
    N.v - N.w > 0.4773 ∧
    N.W < 0.160 := by
  have hb := sec4_full_budget N
  have hv := sec4_V_nonneg N
  have hw := sec4_W_upper N
  unfold NodeData.v
  norm_num [P4, k04, M4, mu4, sigma4, s4] at hb ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    linarith only [hb, hv, hw, N.hd, N.hb, N.hj, N.hw, N.he, N.hX, N.hH, N.hci]

private theorem sec4_Zb_delta_upper (N : NodeData) :
    N.Zb + 0.732 * N.Δi < 0.684 := by
  have hb := sec4_angular_budget N
  have hd := sec4_Dbar_lower N
  have hv := (sec4_budget_and_extra N).2.2.2.2.1
  unfold NodeData.Zb
  norm_num [P4, sigma4, s4, gamma4] at hb hd hv ⊢
  linarith only [hb, hd, hv, N.hΔi_pos, N.hX, N.hw, N.hd, N.hj, N.hb, N.he,
    N.hH, sec4_V_nonneg N]

/-- **Theorem 4.2b (§4.3, Radius bound `(4.4)`).** -/
theorem sec4_radius_bound (N : NodeData)
    (hz : N.z ≤ N.Zb + 0.732 * (N.Δi - 2 * N.l)) :
    N.z < 0.684 := by
  have h := sec4_Zb_delta_upper N
  norm_num at hz h ⊢
  linarith only [hz, h, sec4_l_nonneg N]

/-- **Theorem 4.5a (§4.5, Lower bound `(4.8)` and upper bound on `Φ`).** -/
theorem sec4_phi_bounds (N : NodeData) :
    N.Phi + Cstar4 ≥ 2.30 * N.X + 0.788 * N.d + 19 * N.j + 1.51 * N.w + 1.36 * N.e +
      0.75 * N.H + 3.02 * N.V ∧
    N.Phi < 0.164 := by
  constructor
  · have hb := sec4_angular_budget N
    have hd := sec4_Dbar_lower N
    have hs := sec4_S_lower N
    have he := sec4_E1_lower N
    have hw := sec4_W_lower N
    have hell := sec4_ell_upper N
    have hB := sec4_V_le_B N
    unfold NodeData.Phi NodeData.v NodeData.Δstar NodeData.Zb Cstar4
    norm_num [P4, s4, mu4, gamma4] at hb hd hs he hw ⊢
    linarith only [hb, hd, hs, he, hw, hell, hB, sec4_l_nonneg N,
      sec4_V_nonneg N, N.hX, N.hd, N.hj, N.hw, N.he, N.hH, N.hb]
  · have hb := sec4_full_budget N
    have hz := sec4_Zb_lower N
    have hw := (sec4_budget_and_extra N).2.2.2.2.2.2.2
    have hs := sec4_delta_star_nonneg N
    unfold NodeData.Phi NodeData.v NodeData.ell
    norm_num [P4, k04, M4, mu4, sigma4, s4, gamma4] at hb hz hw ⊢
    linarith only [hb, hz, hw, hs, sec4_V_nonneg N, N.hd, N.hj, N.hw, N.hb,
      N.he, N.hH, N.hci, N.hm0]

private theorem sec4_ci_budget (N : NodeData) :
    0.266 * N.ci + 0.344 * (N.V + N.w) ≤ 0.01088 := by
  have h := (sec4_budget_and_extra N).1
  norm_num [k04, M4, mu4, sigma4, s4] at h ⊢
  linarith only [h, N.hd, N.hw, N.hci, sec4_V_nonneg N]

private theorem sec4_psi_lower (N : NodeData) :
    2 * N.X / 3 + N.V ≤ N.Y - N.X / 3 + N.w + 2 * N.H / 3 := by
  linarith only [sec4_V_shift N, N.hH]

private theorem sec4_Rcal_bounds (N : NodeData) :
    ((if N.di_is_v then (1 : ℝ) else 0) - 1 / 3) * N.Rcal ≤
        0.448 * N.Rcal + (4 / 3 - 0.896) * N.e ∧
    ((if N.di_is_v then (1 : ℝ) else 0) - 1 / 3) * N.Rcal +
        3 * (if N.di_is_v then 0 else N.e) ≤ (4 / 3 + 11 / 9) * N.e := by
  have hc := N.hDi_choice
  have hd := N.hDvDq
  by_cases hv : N.di_is_v = true
  · rw [if_pos hv] at hc
    simp only [if_pos hv]
    norm_num [s4] at hd ⊢
    constructor <;> linarith only [hc, hd, N.he, N.hRcal]
  · rw [if_neg hv] at hc
    simp only [if_neg hv]
    norm_num [s4] at hd ⊢
    constructor <;> linarith only [hc, hd, N.he, N.hRcal]

/-- **Theorem 4.5b (§4.5, Bounds `(4.9)` on `G` and `G_×`).** -/
theorem sec4_G_bounds (N : NodeData) (G Gx : ℝ)
    (hG : G ≤ 0.399 - N.d / 2 - 3 * N.j - (N.Y - N.X / 3 + N.w + 2 * N.H / 3) +
      0.266 * N.ci - 4 * N.e / 3 + ((if N.di_is_v then (1 : ℝ) else 0) - 1 / 3) * N.Rcal)
    (hGx : Gx ≤ G + 3 * (N.v + (if N.di_is_v then 0 else N.e) - N.ci) - 3) :
    G + 0.448 * N.Qcal ≤ 0.40988 - N.d / 2 - 3 * N.j ∧
    Gx ≤ -1.0525 + 1.015 * N.Phi ∧
    Gx < 0 := by
  obtain ⟨hr, hrx⟩ := sec4_Rcal_bounds N
  obtain ⟨hphi, hphi'⟩ := sec4_phi_bounds N
  have hci := sec4_ci_budget N
  have hpsi := sec4_psi_lower N
  have hg : G + 0.448 * N.Qcal ≤ 0.40988 - N.d / 2 - 3 * N.j := by
    unfold NodeData.Qcal
    norm_num at hG hr hci ⊢
    linarith only [hG, hr, hci, N.hH_eq, N.hmY, sec4_YX_le_V N, N.hX, N.hH]
  have hgx : Gx ≤ -1.0525 + 1.015 * N.Phi := by
    unfold NodeData.v at hGx
    norm_num [Cstar4, sigma4, s4, gamma4] at hG hGx hphi ⊢
    rw [show (4 / 3 + 11 / 9 : ℝ) = 23 / 9 by norm_num] at hrx
    linarith only [hG, hGx, hrx, hphi, hpsi, N.hX, N.hd, N.hj, N.hw, N.he,
      N.hH, N.hci, sec4_V_nonneg N]
  refine ⟨hg, hgx, ?_⟩
  norm_num at hgx hphi'
  linarith only [hgx, hphi']

private theorem sec4_edge_parameter (N : NodeData)
    (hp : 0 < N.Phi)
    (hz : N.z ≤ N.Zb + 0.732 * (N.Δi - 2 * N.l)) :
    ∃ β : ℝ, 1.10 ≤ β ∧ β ≤ 1.87 ∧
      A04 * β = gamma4 * max N.z N.Zb + N.Phi + 0.128 * N.W := by
  have hzl := sec4_Zb_lower N
  have hzu : N.Zb < 0.684 := by
    have h := sec4_Zb_delta_upper N
    norm_num at h ⊢
    linarith only [h, N.hΔi_pos]
  have hylo : 0.537 ≤ max N.z N.Zb :=
    le_trans hzl (le_max_right _ _)
  have hyhi : max N.z N.Zb < 0.684 :=
    max_lt (sec4_radius_bound N hz) hzu
  have hwlo := sec4_W_nonneg N
  have hwhi := (sec4_budget_and_extra N).2.2.2.2.2.2.2
  have hphi := (sec4_phi_bounds N).2
  obtain ⟨β, heq⟩ :
      ∃ β : ℝ, A04 * β = gamma4 * max N.z N.Zb + N.Phi + 0.128 * N.W := by
    refine ⟨(gamma4 * max N.z N.Zb + N.Phi + 0.128 * N.W) / A04, ?_⟩
    rw [mul_comm, div_mul_cancel₀ _ (by norm_num [A04] : A04 ≠ 0)]
  refine ⟨β, ?_, ?_, heq⟩
  · rw [show (0.537 : ℝ) = 537 / 1000 by norm_num] at hylo
    norm_num [A04, gamma4] at heq ⊢
    linarith only [heq, hylo, hwlo, hp]
  · rw [show (0.684 : ℝ) = 171 / 250 by norm_num] at hyhi
    norm_num [A04, gamma4] at heq hwhi hphi ⊢
    linarith only [heq, hyhi, hwhi, hphi]

private theorem sec4_edge_left (N T : NodeData) (β r g : ℝ)
    (hβ : 1.10 ≤ β)
    (heq : A04 * β = gamma4 * max N.z N.Zb + N.Phi + 0.128 * N.W)
    (hr : β ≤ r)
    (hr' : r * (1 - T.d - 2 * T.j) ≤ β)
    (hrev : N.W ≤ r * T.Qcal)
    (hg : g + 0.448 * T.Qcal ≤ 0.40988 - T.d / 2 - 3 * T.j) :
    r * g < gamma4 * max N.z N.Zb + N.Phi - 0.32 * N.W - eps4 := by
  have hr0 : 0 ≤ r := by
    norm_num at hβ
    linarith only [hβ, hr]
  have hg' : g + 0.448 * T.Qcal ≤ 0.40988 * (1 - T.d - 2 * T.j) := by
    norm_num at hg ⊢
    linarith only [hg, T.hd, T.hj]
  have haux : r * g + 0.448 * N.W ≤ 0.40988 * β := by
    calc
      r * g + 0.448 * N.W ≤ r * g + 0.448 * (r * T.Qcal) := by
        gcongr
      _ = r * (g + 0.448 * T.Qcal) := by ring
      _ ≤ r * (0.40988 * (1 - T.d - 2 * T.j)) :=
        mul_le_mul_of_nonneg_left hg' hr0
      _ = 0.40988 * (r * (1 - T.d - 2 * T.j)) := by ring
      _ ≤ 0.40988 * β :=
        mul_le_mul_of_nonneg_left hr' (by norm_num)
  norm_num [gamma4, A04, eps4] at heq hβ haux ⊢
  linarith only [heq, hβ, haux]

private theorem sec4_edge_right (N T : NodeData) (β r gx : ℝ)
    (hp : 0 < N.Phi)
    (hβ : 1.10 ≤ β)
    (hβ' : β ≤ 1.87)
    (heq : A04 * β = gamma4 * max N.z N.Zb + N.Phi + 0.128 * N.W)
    (hr : β ≤ r)
    (hgx : gx ≤ -1.0525 + 1.015 * T.Phi)
    (ht : T.Phi ≤ N.Phi + eps4) :
    3 * N.z + r * gx < gamma4 * max N.z N.Zb + N.Phi - 0.32 * N.W - eps4 := by
  have hβ0 : 0 ≤ β := by
    norm_num at hβ
    linarith only [hβ]
  have hp' : 0 ≤ N.Phi + eps4 := by
    norm_num [eps4]
    linarith only [hp]
  have hgx0 : gx ≤ 0 := by
    have h := (sec4_phi_bounds T).2
    norm_num at h hgx
    linarith only [h, hgx]
  have hgx' : gx ≤ -1.0525 + 1.015 * (N.Phi + eps4) := by
    norm_num [eps4] at hgx ht ⊢
    linarith only [hgx, ht]
  have haux :
      r * gx ≤ -1.0525 * β + 1.015 * (1.87 * (N.Phi + eps4)) := by
    calc
      r * gx ≤ β * gx := mul_le_mul_of_nonpos_right hr hgx0
      _ ≤ β * (-1.0525 + 1.015 * (N.Phi + eps4)) :=
        mul_le_mul_of_nonneg_left hgx' hβ0
      _ = -1.0525 * β + 1.015 * (β * (N.Phi + eps4)) := by ring
      _ ≤ -1.0525 * β + 1.015 * (1.87 * (N.Phi + eps4)) := by
        have hm := mul_le_mul_of_nonneg_right hβ' hp'
        norm_num [eps4] at hm ⊢
        linarith only [hm]
  have hz : N.z ≤ max N.z N.Zb := le_max_left _ _
  have hw := sec4_W_nonneg N
  norm_num [A04, gamma4, eps4] at haux heq hβ ⊢
  linarith only [haux, heq, hβ, hz, hw, hp]

private theorem sec4_edge_gain (N T : NodeData) (β r g gx : ℝ)
    (hp : 0 < N.Phi)
    (hβ : 1.10 ≤ β)
    (hβ' : β ≤ 1.87)
    (heq : A04 * β = gamma4 * max N.z N.Zb + N.Phi + 0.128 * N.W)
    (hr : β ≤ r)
    (hr' : r * (1 - T.d - 2 * T.j) ≤ β)
    (hrev : N.W ≤ r * T.Qcal)
    (hg : g + 0.448 * T.Qcal ≤ 0.40988 - T.d / 2 - 3 * T.j)
    (hgx : gx ≤ -1.0525 + 1.015 * T.Phi)
    (hcross : gamma4 * max N.z N.Zb + N.Phi - 0.32 * N.W - eps4 ≤
      max (r * g) (3 * N.z + r * gx)) :
    N.Phi + eps4 < T.Phi := by
  apply lt_of_not_ge
  intro ht
  have hleft := sec4_edge_left N T β r g hβ heq hr hr' hrev hg
  have hright := sec4_edge_right N T β r gx hp hβ hβ' heq hr hgx ht
  exact (not_lt_of_ge hcross) (max_lt hleft hright)

/-- **Theorem 4.5c (§4.5, Single-edge strict increase and 17,000-edge tree contradiction).**
Given a tree of depth `17000` where every positive nonterminal node `N` has children for all mesh
edges `b_* ∈ [1.10, 1.87]` in steps of `ε = 0.00001` satisfying `(4.2)`, `(4.6)`, `(4.7)`, `(4.9)`,
and `W ≤ λ Qcal'`, any node with `Φ > 0` has a child with `Φ' > Φ + ε`. Consequently `Φ ≤ 0` at
the root (since `Φ < 0.164` and `17000 * 0.00001 = 0.17 > 0.164`). -/
theorem sec4_tree_root_phi_nonpos
    {Tree : ℕ → Type*}
    (node : ∀ k, Tree k → NodeData)
    (child : ∀ k (u : Tree (k + 1)) (bstar : ℝ),
      1.10 ≤ bstar → bstar ≤ 1.87 → Tree k)
    (lam : ∀ k (u : Tree (k + 1)) (bstar : ℝ) (h1 : 1.10 ≤ bstar) (h2 : bstar ≤ 1.87), ℝ)
    (G' Gx' : ∀ k (u : Tree (k + 1)) (bstar : ℝ) (h1 : 1.10 ≤ bstar) (h2 : bstar ≤ 1.87), ℝ)
    (hz_rad : ∀ k (u : Tree k), (node k u).z ≤ (node k u).Zb + 0.732 * ((node k u).Δi - 2 * (node k u).l))
    (hlam1 : ∀ k u bstar h1 h2, bstar ≤ lam k u bstar h1 h2)
    (hlam2 : ∀ k u bstar h1 h2,
      lam k u bstar h1 h2 * (1 - (node k (child k u bstar h1 h2)).d -
        2 * (node k (child k u bstar h1 h2)).j) ≤ bstar)
    (hrev : ∀ k u bstar h1 h2,
      (node (k + 1) u).W ≤ lam k u bstar h1 h2 * (node k (child k u bstar h1 h2)).Qcal)
    (hG' : ∀ k u bstar h1 h2,
      G' k u bstar h1 h2 + 0.448 * (node k (child k u bstar h1 h2)).Qcal ≤
        0.40988 - (node k (child k u bstar h1 h2)).d / 2 -
          3 * (node k (child k u bstar h1 h2)).j)
    (hGx' : ∀ k u bstar h1 h2,
      Gx' k u bstar h1 h2 ≤ -1.0525 + 1.015 * (node k (child k u bstar h1 h2)).Phi)
    (hcross : ∀ k u bstar h1 h2,
      0 < (node (k + 1) u).Phi →
      let N := node (k + 1) u
      let y0 := max N.z N.Zb
      gamma4 * y0 + N.Phi - 0.32 * N.W - eps4 ≤
        max (lam k u bstar h1 h2 * G' k u bstar h1 h2)
          (3 * N.z + lam k u bstar h1 h2 * Gx' k u bstar h1 h2))
    (root : Tree 17000) :
    (node 17000 root).Phi ≤ 0 := by
  have hstep : ∀ k (u : Tree (k + 1)), 0 < (node (k + 1) u).Phi →
      ∃ v : Tree k, (node (k + 1) u).Phi + eps4 < (node k v).Phi := by
    intro k u hp
    obtain ⟨β, h1, h2, heq⟩ :=
      sec4_edge_parameter (node (k + 1) u) hp (hz_rad (k + 1) u)
    refine ⟨child k u β h1 h2, ?_⟩
    exact sec4_edge_gain (node (k + 1) u) (node k (child k u β h1 h2))
      β (lam k u β h1 h2) (G' k u β h1 h2) (Gx' k u β h1 h2)
      hp h1 h2 heq (hlam1 k u β h1 h2) (hlam2 k u β h1 h2)
      (hrev k u β h1 h2) (hG' k u β h1 h2) (hGx' k u β h1 h2)
      (hcross k u β h1 h2 hp)
  have hbound : ∀ k (u : Tree k), 0 < (node k u).Phi →
      (node k u).Phi + (k : ℝ) * eps4 < 0.164 := by
    intro k
    induction k with
    | zero =>
        intro u _
        simpa only [Nat.cast_zero, zero_mul, add_zero] using
          (sec4_phi_bounds (node 0 u)).2
    | succ k ih =>
        intro u hp
        obtain ⟨v, hv⟩ := hstep k u hp
        have hpv : 0 < (node k v).Phi := by
          have he : 0 < eps4 := by norm_num [eps4]
          linarith only [hp, hv, he]
        have hi := ih v hpv
        rw [Nat.cast_succ]
        norm_num [eps4] at hv hi ⊢
        linarith only [hv, hi]
  apply le_of_not_gt
  intro hp
  have h := hbound 17000 root hp
  norm_num [eps4] at h
  linarith only [h, hp]

private theorem sec4_max_cut (x : ℝ) : 0.44 * x ≤ max x 0 := by
  rw [show (0.44 : ℝ) = 11 / 25 by norm_num]
  linarith only [le_max_left x (0 : ℝ), le_max_right x (0 : ℝ)]

/-- **Theorem 4.6 (§4.6, Root two-output-grid contradiction `.080815 < .07975`).**
At the root node with `Φ ≤ 0`, `0 ≤ h ≤ a ≤ 1`, `h ≤ d + 2j`, and the refined/transverse/ancestor
bounds `(4.10)`–`(4.13)`, we derive a contradiction. -/
theorem sec4_root_contradiction (N : NodeData) (a h delta : ℝ)
    (hPhi : N.Phi ≤ 0)
    (hh0 : 0 ≤ h) (hha : h ≤ a) (ha1 : a ≤ 1)
    (hh_bound : h ≤ N.d + 2 * N.j)
    (hfine : (3 - 2 * a + h) + delta ≥ 2 * s4 - 4.5 + N.d / 2 + N.j)
    (hdelta : 2 * delta = 3 - s4 + a + h + 3 * N.X + 4 * (N.Y - N.X) + N.H + 2 * N.e - N.Rcal - 2 * N.l)
    (htrans : (3 - 2 * a + h) + delta ≥
      2 * s4 - 3.5 - N.d / 2 + 3 * N.j + N.X - N.V + N.l - N.w - (s4 - 1) * a + h +
      max ((5 - s4) * h - N.d - 3 * N.w - 2 * N.ell - 6 * N.j) 0) :
    False := by
  have hcut := sec4_max_cut
    ((5 - s4) * h - N.d - 3 * N.w - 2 * N.ell - 6 * N.j)
  have hfirst :
      1.5 * a ≤ 0.5825 + 1.5 * N.X + 2 * N.V + N.H / 2 + N.e -
        N.Rcal / 2 - N.l - N.d / 2 - N.j + 1.5 * h := by
    norm_num [s4] at hfine hdelta ⊢
    linarith only [hfine, hdelta, sec4_YX_le_V N]
  have hsecond :
      0.867 * a ≥ 0.4175 - 0.5 * N.X - 3 * N.V - N.H / 2 - N.e +
        N.Rcal / 2 + 2 * N.l - N.d / 2 + 3 * N.j - N.w - 0.5 * h +
        0.44 * ((5 - s4) * h - N.d - 3 * N.w - 2 * N.ell - 6 * N.j) := by
    have ht := le_trans (add_le_add (le_refl _) hcut) htrans
    norm_num [s4] at ht hdelta ⊢
    linarith only [ht, hdelta, sec4_YX_le_V N]
  have hcomb :
      0.080815 ≤ 3.127 * N.X + 5.036 * N.V + 0.789 * N.H + 1.578 * N.e +
        1.29948 * N.d + 0.35896 * N.j + 2.32 * N.w := by
    have hell := sec4_ell_upper N
    norm_num [s4] at hfirst hsecond ⊢
    linarith only [hfirst, hsecond, hh_bound, hell, sec4_l_nonneg N, N.hRcal]
  have hphi := (sec4_phi_bounds N).1
  have hfinal : 0.080815 ≤ 1.67 * Cstar4 := by
    norm_num at hcomb hphi ⊢
    linarith only [hcomb, hphi, hPhi, N.hX, N.hd, N.hj, N.hw, N.he, N.hH,
      sec4_V_nonneg N]
  norm_num [Cstar4, sigma4, gamma4, s4] at hfinal

end SingletonRect.Sec4
