/-
  ym/TransLink — T45C, UV2 step (f): all translations of the periodic box {-H, …, H-1}^4 at once.  In index coordinates (four digits
  below 2H) the translation by (a0,a1,a2,a3) rotates digit j by a_j; it acts on the link numbers by a permutation, preserves the
  Wilson action and hence every truncated Wilson integral.
    rot, rp          rotation of a digit and its inverse
    mapD, permD      a digitwise map on the link numbers, and that it is a permutation of the links
    quad_map         the four links of a plaquette go to the four links of the translated plaquette
    W_tr             the Wilson action is invariant
    zng_tr           **Z_N(F ∘ translation) = Z_N(F)** for every gauge group with a Haar integral, every β and every order N
    zng_plaq         **Z_N(w_p) is the same for all plaquettes of one plane**
  Lean 4 core only, no axioms.
-/
import ym.PermLink
import ym.PlaqIdx
import ym.ZShift
import ym.WilPart
import ym.PlaqShift

namespace TransLink

open YMChain hiding Site sites up planes tsh
open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem HaarGenP PlaqAlg PlaqRefl SiteSum TorusSh TorusRefl WilsonMatch
  GapWilson BoxMap PermLink ExpProdE

/-! ## the rotation of one digit -/

def nx (H c : Nat) : Nat := if c < 2 * H then nxt H c else c

def pv (H : Nat) : Nat → Nat
  | 0 => if 0 < 2 * H then Nat.pred (2 * H) else 0
  | c + 1 => if c + 1 < 2 * H then c else c + 1

theorem nx_s (H c : Nat) (h : c < 2 * H) : nx H c = nxt H c := if_pos h

theorem nx_lt (H c : Nat) (h : c < 2 * H) : nx H c < 2 * H := by
  rw [nx_s H c h]
  exact nxt_lt H c h

theorem pv_nx (H c : Nat) : pv H (nx H c) = c := by
  cases Nat.lt_or_ge c (2 * H) with
  | inl h =>
    rw [nx_s H c h]
    unfold nxt
    cases Nat.lt_or_ge (c + 1) (2 * H) with
    | inl g =>
      rw [if_neg (fun e => Nat.lt_irrefl (2 * H) (by rw [e] at g; exact g))]
      show (if c + 1 < 2 * H then c else c + 1) = c
      rw [if_pos g]
    | inr g =>
      have e : c + 1 = 2 * H := Nat.le_antisymm h g
      rw [if_pos e]
      show (if 0 < 2 * H then Nat.pred (2 * H) else 0) = c
      rw [if_pos (Nat.lt_of_le_of_lt (Nat.zero_le c) h), ← e]
      rfl
  | inr h =>
    have q : ¬ c < 2 * H := Nat.not_lt_of_le h
    rw [show nx H c = c from if_neg q]
    cases c with
    | zero => exact if_neg q
    | succ k => exact if_neg q

theorem nx_pv (H c : Nat) : nx H (pv H c) = c := by
  cases c with
  | zero =>
    show nx H (if 0 < 2 * H then Nat.pred (2 * H) else 0) = 0
    cases Nat.lt_or_ge 0 (2 * H) with
    | inl h =>
      rw [if_pos h]
      have e : Nat.pred (2 * H) + 1 = 2 * H := by
        cases q : 2 * H with
        | zero =>
          rw [q] at h
          exact absurd h (Nat.lt_irrefl 0)
        | succ k => rfl
      have l : Nat.pred (2 * H) < 2 * H := Nat.le_of_eq e
      rw [nx_s H _ l]
      exact if_pos e
    | inr h =>
      have q : ¬ 0 < 2 * H := Nat.not_lt_of_le h
      rw [if_neg q]
      exact if_neg q
  | succ k =>
    show nx H (if k + 1 < 2 * H then k else k + 1) = k + 1
    cases Nat.lt_or_ge (k + 1) (2 * H) with
    | inl h =>
      rw [if_pos h, nx_s H k (Nat.lt_of_succ_lt h)]
      exact if_neg (fun e => Nat.lt_irrefl (2 * H) (by rw [e] at h; exact h))
    | inr h =>
      have q : ¬ k + 1 < 2 * H := Nat.not_lt_of_le h
      rw [if_neg q]
      exact if_neg q

theorem pv_lt (H c : Nat) (h : c < 2 * H) : pv H c < 2 * H := by
  cases Nat.lt_or_ge (pv H c) (2 * H) with
  | inl g => exact g
  | inr g =>
    have e := nx_pv H c
    rw [show nx H (pv H c) = pv H c from if_neg (Nat.not_lt_of_le g)] at e
    rw [e] at g
    exact absurd h (Nat.not_lt_of_le g)

def rot (H : Nat) : Nat → Nat → Nat
  | 0, c => c
  | a + 1, c => nx H (rot H a c)

def rp (H : Nat) : Nat → Nat → Nat
  | 0, c => c
  | a + 1, c => rp H a (pv H c)

theorem rp_rot (H : Nat) : ∀ a c, rp H a (rot H a c) = c
  | 0, _ => rfl
  | a + 1, c => by
    show rp H a (pv H (nx H (rot H a c))) = c
    rw [pv_nx, rp_rot H a c]

theorem rot_rp (H : Nat) : ∀ a c, rot H a (rp H a c) = c
  | 0, _ => rfl
  | a + 1, c => by
    show nx H (rot H a (rp H a (pv H c))) = c
    rw [rot_rp H a (pv H c), nx_pv]

theorem rot_lt (H : Nat) : ∀ a c, c < 2 * H → rot H a c < 2 * H
  | 0, _, h => h
  | a + 1, c, h => nx_lt H _ (rot_lt H a c h)

theorem rp_lt (H : Nat) : ∀ a c, c < 2 * H → rp H a c < 2 * H
  | 0, _, h => h
  | a + 1, c, h => rp_lt H a _ (pv_lt H c h)

/-- rotations commute with the periodic successor -/
theorem rot_nxt (H : Nat) : ∀ a c, c < 2 * H → rot H a (nxt H c) = nxt H (rot H a c)
  | 0, _, _ => rfl
  | a + 1, c, h => by
    show nx H (rot H a (nxt H c)) = nxt H (nx H (rot H a c))
    have l := rot_lt H a c h
    rw [rot_nxt H a c h, nx_s H _ (nxt_lt H _ l), nx_s H _ l]

/-- rotating 0 by i gives i -/
theorem rot_zero (H : Nat) : ∀ i, i < 2 * H → rot H i 0 = i
  | 0, _ => rfl
  | i + 1, h => by
    show nx H (rot H i 0) = i + 1
    rw [rot_zero H i (Nat.lt_of_succ_lt h), nx_s H i (Nat.lt_of_succ_lt h)]
    exact if_neg (fun e => Nat.lt_irrefl (2 * H) (by rw [e] at h; exact h))

theorem sum_lt (f g : Nat → Q) : ∀ n, (∀ i, i < n → f i = g i) → sumR ratR f n = sumR ratR g n
  | 0, _ => rfl
  | n + 1, e => by
    show ratR.add (sumR ratR f n) (f n) = ratR.add (sumR ratR g n) (g n)
    rw [sum_lt f g n (fun i h => e i (Nat.lt_succ_of_lt h)), e n (Nat.lt_succ_self n)]

theorem sum_nx (H : Nat) (g : Nat → Q) : sumR ratR (fun i => g (nx H i)) (2 * H) = sumR ratR g (2 * H) := by
  rw [sum_lt (fun i => g (nx H i)) (fun i => g (nxt H i)) (2 * H) (fun i h => congrArg g (nx_s H i h))]
  cases q : 2 * H with
  | zero => rfl
  | succ n =>
    rw [sumR_split ratR g n]
    show ratR.add (sumR ratR (fun i => g (nxt H i)) n) (g (nxt H n)) = _
    rw [show nxt H n = 0 from if_pos q.symm, sum_lt (fun i => g (nxt H i)) (fun i => g (i + 1)) n (fun i h => congrArg g (if_neg (fun e => by
      rw [q] at e
      rw [Nat.succ.inj e] at h
      exact Nat.lt_irrefl n h)))]
    exact ratR.add_comm _ _

theorem sum_rot (H : Nat) : ∀ (a : Nat) (g : Nat → Q), sumR ratR (fun i => g (rot H a i)) (2 * H) = sumR ratR g (2 * H)
  | 0, _ => rfl
  | a + 1, g => (sum_rot H a (fun i => g (nx H i))).trans (sum_nx H g)

/-! ## the link numbers -/

/-- the digitwise map of a link number -/
def mapD (H : Nat) (f0 f1 f2 f3 : Nat → Nat) (c : Nat) : Nat :=
  idxL H (f0 (dm (2 * H) (dm (2 * H) (dm (2 * H) (dm 4 c).1).1).1).1) (f1 (dm (2 * H) (dm (2 * H) (dm (2 * H) (dm 4 c).1).1).1).2)
    (f2 (dm (2 * H) (dm (2 * H) (dm 4 c).1).1).2) (f3 (dm (2 * H) (dm 4 c).1).2) (dm 4 c).2

theorem mapD_idx (H : Nat) (f0 f1 f2 f3 : Nat → Nat) (i0 i1 i2 i3 m : Nat) (h1 : i1 < 2 * H) (h2 : i2 < 2 * H) (h3 : i3 < 2 * H) (hm : m < 4) :
    mapD H f0 f1 f2 f3 (idxL H i0 i1 i2 i3 m) = idxL H (f0 i0) (f1 i1) (f2 i2) (f3 i3) m := by
  have d4 : dm 4 (idxL H i0 i1 i2 i3 m) = (((i0 * (2 * H) + i1) * (2 * H) + i2) * (2 * H) + i3, m) := dm_eq 4 _ m hm
  have d3 : dm (2 * H) (dm 4 (idxL H i0 i1 i2 i3 m)).1 = ((i0 * (2 * H) + i1) * (2 * H) + i2, i3) := by
    rw [d4]
    exact dm_eq (2 * H) _ i3 h3
  have d2 : dm (2 * H) (dm (2 * H) (dm 4 (idxL H i0 i1 i2 i3 m)).1).1 = (i0 * (2 * H) + i1, i2) := by
    rw [d3]
    exact dm_eq (2 * H) _ i2 h2
  have d1 : dm (2 * H) (dm (2 * H) (dm (2 * H) (dm 4 (idxL H i0 i1 i2 i3 m)).1).1).1 = (i0, i1) := by
    rw [d2]
    exact dm_eq (2 * H) _ i1 h1
  unfold mapD
  rw [d1, d2, d3, d4]

/-- the digits of a link number -/
theorem digits (H c : Nat) (hH : 0 < 2 * H) : ∃ i0 i1 i2 i3 m, i1 < 2 * H ∧ i2 < 2 * H ∧ i3 < 2 * H ∧ m < 4 ∧ c = idxL H i0 i1 i2 i3 m := by
  obtain ⟨a, m, hm, e⟩ := VarDec.dm_ex 4 (Nat.succ_pos 3) c
  obtain ⟨b, i3, h3, e3⟩ := VarDec.dm_ex (2 * H) hH a
  obtain ⟨d, i2, h2, e2⟩ := VarDec.dm_ex (2 * H) hH b
  obtain ⟨i0, i1, h1, e1⟩ := VarDec.dm_ex (2 * H) hH d
  exact ⟨i0, i1, i2, i3, m, h1, h2, h3, hm, by
    rw [e, e3, e2, e1]
    rfl⟩

theorem nL_eq (H : Nat) : nLinks H = 2 * H * (2 * H) * (2 * H) * (2 * H) * 4 := by
  have p : ∀ x : Nat, x ^ 4 = 1 * x * x * x * x := fun _ => rfl
  unfold nLinks
  rw [p, Nat.one_mul]

theorem idx_lt (H i0 i1 i2 i3 m : Nat) (h0 : i0 < 2 * H) (h1 : i1 < 2 * H) (h2 : i2 < 2 * H) (h3 : i3 < 2 * H) (hm : m < 4) :
    idxL H i0 i1 i2 i3 m < nLinks H := by
  rw [nL_eq]
  exact stack (stack (stack (stack h0 h1) h2) h3) hm

theorem top_lt (H i0 i1 i2 i3 m : Nat) (h : idxL H i0 i1 i2 i3 m < nLinks H) : i0 < 2 * H := by
  cases Nat.lt_or_ge i0 (2 * H) with
  | inl g => exact g
  | inr g =>
    rw [nL_eq] at h
    have a1 := Nat.le_trans (Nat.mul_le_mul g (Nat.le_refl (2 * H))) (Nat.le_add_right _ i1)
    have a2 := Nat.le_trans (Nat.mul_le_mul a1 (Nat.le_refl (2 * H))) (Nat.le_add_right _ i2)
    have a3 := Nat.le_trans (Nat.mul_le_mul a2 (Nat.le_refl (2 * H))) (Nat.le_add_right _ i3)
    have a4 := Nat.le_trans (Nat.mul_le_mul a3 (Nat.le_refl 4)) (Nat.le_add_right _ m)
    exact absurd h (Nat.not_lt_of_le a4)

/-- the link permutation of the translation by (a0,a1,a2,a3), and its inverse -/
def sg (H a0 a1 a2 a3 : Nat) : Nat → Nat := mapD H (rot H a0) (rot H a1) (rot H a2) (rot H a3)
def tg (H a0 a1 a2 a3 : Nat) : Nat → Nat := mapD H (rp H a0) (rp H a1) (rp H a2) (rp H a3)

theorem permD (H a0 a1 a2 a3 : Nat) (hH : 0 < 2 * H) : Perm (nLinks H) (sg H a0 a1 a2 a3) (tg H a0 a1 a2 a3) where
  lt := fun c hc => by
    obtain ⟨i0, i1, i2, i3, m, h1, h2, h3, hm, e⟩ := digits H c hH
    rw [e] at hc ⊢
    have h0 := top_lt H _ _ _ _ _ hc
    unfold tg
    rw [mapD_idx H _ _ _ _ i0 i1 i2 i3 m h1 h2 h3 hm]
    exact idx_lt H _ _ _ _ _ (rp_lt H a0 _ h0) (rp_lt H a1 _ h1) (rp_lt H a2 _ h2) (rp_lt H a3 _ h3) hm
  st := fun c _ => by
    obtain ⟨i0, i1, i2, i3, m, h1, h2, h3, hm, e⟩ := digits H c hH
    rw [e]
    unfold sg tg
    rw [mapD_idx H _ _ _ _ i0 i1 i2 i3 m h1 h2 h3 hm, mapD_idx H _ _ _ _ _ _ _ _ m (rp_lt H a1 _ h1) (rp_lt H a2 _ h2) (rp_lt H a3 _ h3) hm,
      rot_rp, rot_rp, rot_rp, rot_rp]
  ts := fun c _ => by
    obtain ⟨i0, i1, i2, i3, m, h1, h2, h3, hm, e⟩ := digits H c hH
    rw [e]
    unfold sg tg
    rw [mapD_idx H _ _ _ _ i0 i1 i2 i3 m h1 h2 h3 hm, mapD_idx H _ _ _ _ _ _ _ _ m (rot_lt H a1 _ h1) (rot_lt H a2 _ h2) (rot_lt H a3 _ h3) hm,
      rp_rot, rp_rot, rp_rot, rp_rot]

/-! ## the variables -/

/-- the renaming of the variables given by a map of link numbers -/
def renV (B : Nat) (σ : Nat → Nat) (v : Nat) : Nat := σ (dm B v).1 * B + (dm B v).2

theorem isRen (B : Nat) (σ : Nat → Nat) : IsRen B σ (renV B σ) := fun d r hr => by
  unfold renV
  rw [dm_eq B d r hr]

theorem lk_val (N : Nat) (σ : Nat → Nat) (ρ : Nat → Q) (k i j : Nat) (hi : i < N) (hj : j < N) :
    evCM (fun v => ρ (renV (2 * N * N) σ v)) (cmVar N (k * (2 * N * N))) i j = evCM ρ (cmVar N (σ k * (2 * N * N))) i j := by
  rw [MatEval.ev_cmVar, MatEval.ev_cmVar]
  have m : ∀ r, r < 2 * N * N → ρ (renV (2 * N * N) σ (k * (2 * N * N) + r)) = ρ (σ k * (2 * N * N) + r) := fun r hr =>
    congrArg ρ (isRen (2 * N * N) σ k r hr)
  have m0 := m _ (MatEval.coord_lt0 N i j hi hj)
  have m1 := m _ (MatEval.coord_lt1 N i j hi hj)
  exact MatEval.pair_eq m0 m1

/-- the renamed quadruple -/
def qm (σ : Nat → Nat) (q : Nat × Nat × Nat × Nat) : Nat × Nat × Nat × Nat := (σ q.1, σ q.2.1, σ q.2.2.1, σ q.2.2.2)

/-- w_p of a quadruple -/
def wx (N : Nat) (q : Nat × Nat × Nat × Nat) : MP := PlaqW.wM N q.1 q.2.1 q.2.2.1 q.2.2.2

theorem w_val (N : Nat) (hN : 0 < N) (σ : Nat → Nat) (ρ : Nat → Q) (q : Nat × Nat × Nat × Nat) :
    evP (fun v => ρ (renV (2 * N * N) σ v)) (wx N q) = evP ρ (wx N (qm σ q)) := by
  have a := wM_ev N hN (fun v => ρ (renV (2 * N * N) σ v)) q
  have b := wM_ev N hN ρ (qm σ q)
  have e : evP (fun v => ρ (renV (2 * N * N) σ v)) (rq N q) = evP ρ (rq N (qm σ q)) :=
    plaq_same ρ (fun v => ρ (renV (2 * N * N) σ v)) N (cmVar N (q.1 * (2 * N * N))) (cmVar N (q.2.1 * (2 * N * N)))
      (cmVar N (q.2.2.1 * (2 * N * N))) (cmVar N (q.2.2.2 * (2 * N * N))) (cmVar N (σ q.1 * (2 * N * N)))
      (cmVar N (σ q.2.1 * (2 * N * N))) (cmVar N (σ q.2.2.1 * (2 * N * N))) (cmVar N (σ q.2.2.2 * (2 * N * N)))
      (fun i j hi hj => lk_val N σ ρ q.1 i j hi hj) (fun i j hi hj => lk_val N σ ρ q.2.1 i j hi hj)
      (fun i j hi hj => lk_val N σ ρ q.2.2.1 i j hi hj) (fun i j hi hj => lk_val N σ ρ q.2.2.2 i j hi hj)
  rw [e] at a
  exact a.trans b.symm

/-! ## the plaquettes -/

/-- the four links of the plaquette (z, μ, ν) -/
def qd (H : Nat) (z : Site) (pl : Dir × Dir) : Nat × Nat × Nat × Nat :=
  (linkIdx H z pl.1, linkIdx H (z.sh H pl.1) pl.2, linkIdx H (z.sh H pl.2) pl.1, linkIdx H z pl.2)

theorem lk_map (H a0 a1 a2 a3 i0 i1 i2 i3 : Nat) (h1 : i1 < 2 * H) (h2 : i2 < 2 * H) (h3 : i3 < 2 * H) (ν : Dir) :
    linkIdx H (site H (rot H a0 i0) (rot H a1 i1) (rot H a2 i2) (rot H a3 i3)) ν = sg H a0 a1 a2 a3 (linkIdx H (site H i0 i1 i2 i3) ν) := by
  rw [linkIdx_site, linkIdx_site]
  exact (mapD_idx H _ _ _ _ i0 i1 i2 i3 ν.idx h1 h2 h3 (TorusIdx.idx_lt ν)).symm

theorem sh0 (H i0 i1 i2 i3 : Nat) : (site H i0 i1 i2 i3).sh H .d0 = site H (nxt H i0) i1 i2 i3 := by
  show (⟨up H (Int.ofNat i0 - Int.ofNat H), _, _, _⟩ : Site) = _
  rw [up_site]
  rfl
theorem sh1 (H i0 i1 i2 i3 : Nat) : (site H i0 i1 i2 i3).sh H .d1 = site H i0 (nxt H i1) i2 i3 := by
  show (⟨_, up H (Int.ofNat i1 - Int.ofNat H), _, _⟩ : Site) = _
  rw [up_site]
  rfl
theorem sh2 (H i0 i1 i2 i3 : Nat) : (site H i0 i1 i2 i3).sh H .d2 = site H i0 i1 (nxt H i2) i3 := by
  show (⟨_, _, up H (Int.ofNat i2 - Int.ofNat H), _⟩ : Site) = _
  rw [up_site]
  rfl
theorem sh3 (H i0 i1 i2 i3 : Nat) : (site H i0 i1 i2 i3).sh H .d3 = site H i0 i1 i2 (nxt H i3) := by
  show (⟨_, _, _, up H (Int.ofNat i3 - Int.ofNat H)⟩ : Site) = _
  rw [up_site]
  rfl

theorem lk_sh (H a0 a1 a2 a3 i0 i1 i2 i3 : Nat) (h0 : i0 < 2 * H) (h1 : i1 < 2 * H) (h2 : i2 < 2 * H) (h3 : i3 < 2 * H) (ν : Dir) : ∀ μ : Dir,
    linkIdx H ((site H (rot H a0 i0) (rot H a1 i1) (rot H a2 i2) (rot H a3 i3)).sh H μ) ν =
      sg H a0 a1 a2 a3 (linkIdx H ((site H i0 i1 i2 i3).sh H μ) ν)
  | .d0 => by
    rw [sh0, sh0, ← rot_nxt H a0 i0 h0]
    exact lk_map H a0 a1 a2 a3 _ _ _ _ h1 h2 h3 ν
  | .d1 => by
    rw [sh1, sh1, ← rot_nxt H a1 i1 h1]
    exact lk_map H a0 a1 a2 a3 _ _ _ _ (nxt_lt H _ h1) h2 h3 ν
  | .d2 => by
    rw [sh2, sh2, ← rot_nxt H a2 i2 h2]
    exact lk_map H a0 a1 a2 a3 _ _ _ _ h1 (nxt_lt H _ h2) h3 ν
  | .d3 => by
    rw [sh3, sh3, ← rot_nxt H a3 i3 h3]
    exact lk_map H a0 a1 a2 a3 _ _ _ _ h1 h2 (nxt_lt H _ h3) ν

/-- **the links of the translated plaquette** -/
theorem quad_map (H a0 a1 a2 a3 i0 i1 i2 i3 : Nat) (h0 : i0 < 2 * H) (h1 : i1 < 2 * H) (h2 : i2 < 2 * H) (h3 : i3 < 2 * H) (pl : Dir × Dir) :
    qd H (site H (rot H a0 i0) (rot H a1 i1) (rot H a2 i2) (rot H a3 i3)) pl = qm (sg H a0 a1 a2 a3) (qd H (site H i0 i1 i2 i3) pl) := by
  unfold qd qm
  rw [lk_map H a0 a1 a2 a3 i0 i1 i2 i3 h1 h2 h3 pl.1, lk_map H a0 a1 a2 a3 i0 i1 i2 i3 h1 h2 h3 pl.2,
    lk_sh H a0 a1 a2 a3 i0 i1 i2 i3 h0 h1 h2 h3 pl.2 pl.1, lk_sh H a0 a1 a2 a3 i0 i1 i2 i3 h0 h1 h2 h3 pl.1 pl.2]

/-! ## the action -/

theorem sF_plaq (H : Nat) (f : Nat × Nat × Nat × Nat → Q) : ∀ l : List Site,
    sF f (l.foldr (fun z acc => quads H z ++ acc) []) = sF (fun z => sF (fun pl => f (qd H z pl)) planes) l
  | [] => rfl
  | z :: l => by
    show sF f (quads H z ++ l.foldr (fun z acc => quads H z ++ acc) []) = ratR.add _ (sF (fun z => sF (fun pl => f (qd H z pl)) planes) l)
    rw [sF_app, sF_plaq H f l]
    have e : sF f (quads H z) = sF (fun pl => f (qd H z pl)) planes := sF_map f (qd H z) planes
    rw [e]

theorem sF_ext {A : Type} (f g : A → Q) (e : ∀ a, f a = g a) : ∀ l : List A, sF f l = sF g l
  | [] => rfl
  | a :: l => by
    show ratR.add (f a) (sF f l) = ratR.add (g a) (sF g l)
    rw [e a, sF_ext f g e l]

/-- the Wilson action as a sum over sites and planes -/
theorem W_sum (G : GG) (hN : 0 < G.N) (H : Nat) (ρ : Nat → Q) :
    evP ρ (wilsonSumG G H) = sF (fun z => sF (fun pl => evP ρ (wx G.N (qd H z pl))) planes) (sites H) := by
  have a := (wsum_ev G hN H ρ).symm.trans (sumR_nth (fun q => evP ρ (wx G.N q)) (plaqL H))
  exact a.trans (sF_plaq H (fun q => evP ρ (wx G.N q)) (sites H))

/-- **the Wilson action is invariant under all translations** -/
theorem W_tr (G : GG) (hN : 0 < G.N) (H a0 a1 a2 a3 : Nat) (ρ : Nat → Q) :
    evP (fun v => ρ (renV (2 * G.N * G.N) (sg H a0 a1 a2 a3) v)) (wilsonSumG G H) = evP ρ (wilsonSumG G H) := by
  rw [W_sum G hN, W_sum G hN, sites_sF, sites_sF]
  have key : ∀ i0 i1 i2 i3, i0 < 2 * H → i1 < 2 * H → i2 < 2 * H → i3 < 2 * H →
      sF (fun pl => evP (fun v => ρ (renV (2 * G.N * G.N) (sg H a0 a1 a2 a3) v)) (wx G.N (qd H (site H i0 i1 i2 i3) pl))) planes =
        sF (fun pl => evP ρ (wx G.N (qd H (site H (rot H a0 i0) (rot H a1 i1) (rot H a2 i2) (rot H a3 i3)) pl))) planes :=
    fun i0 i1 i2 i3 h0 h1 h2 h3 => sF_ext _ _ (fun pl => by
      rw [w_val G.N hN, quad_map H a0 a1 a2 a3 i0 i1 i2 i3 h0 h1 h2 h3 pl]) planes
  let g : Nat → Nat → Nat → Nat → Q := fun i0 i1 i2 i3 => sF (fun pl => evP ρ (wx G.N (qd H (site H i0 i1 i2 i3) pl))) planes
  refine Eq.trans (sum_lt _ (fun i0 => sumR ratR (fun i1 => sumR ratR (fun i2 => sumR ratR (fun i3 =>
      g (rot H a0 i0) (rot H a1 i1) (rot H a2 i2) (rot H a3 i3)) (2 * H)) (2 * H)) (2 * H)) (2 * H) (fun i0 h0 =>
    sum_lt _ _ (2 * H) (fun i1 h1 => sum_lt _ _ (2 * H) (fun i2 h2 => sum_lt _ _ (2 * H) (fun i3 h3 => key i0 i1 i2 i3 h0 h1 h2 h3))))) ?_
  refine Eq.trans (sumR_ext ratR _ (fun i0 => sumR ratR (fun i1 => sumR ratR (fun i2 => sumR ratR (fun i3 =>
      g (rot H a0 i0) i1 i2 i3) (2 * H)) (2 * H)) (2 * H)) (fun i0 => ?_) _) (sum_rot H a0 (fun i0 => sumR ratR (fun i1 =>
        sumR ratR (fun i2 => sumR ratR (fun i3 => g i0 i1 i2 i3) (2 * H)) (2 * H)) (2 * H)))
  refine Eq.trans (sumR_ext ratR _ (fun i1 => sumR ratR (fun i2 => sumR ratR (fun i3 =>
      g (rot H a0 i0) (rot H a1 i1) i2 i3) (2 * H)) (2 * H)) (fun i1 => ?_) _) (sum_rot H a1 (fun i1 =>
        sumR ratR (fun i2 => sumR ratR (fun i3 => g (rot H a0 i0) i1 i2 i3) (2 * H)) (2 * H)))
  refine Eq.trans (sumR_ext ratR _ (fun i2 => sumR ratR (fun i3 =>
      g (rot H a0 i0) (rot H a1 i1) (rot H a2 i2) i3) (2 * H)) (fun i2 => sum_rot H a3 (fun i3 => g (rot H a0 i0) (rot H a1 i1) (rot H a2 i2) i3)) _)
    (sum_rot H a2 (fun i2 => sumR ratR (fun i3 => g (rot H a0 i0) (rot H a1 i1) i2 i3) (2 * H)))

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
theorem integ_tr (hN : 0 < G.N) (H : Nat) (hH : 0 < 2 * H) (a0 a1 a2 a3 : Nat) (F : MP) (j : Nat) :
    integG G h H (mpMul (renP (renV (2 * G.N * G.N) (sg H a0 a1 a2 a3)) F) (mpPow (wilsonSumG G H) j)) =
      integG G h H (mpMul F (mpPow (wilsonSumG G H) j)) := by
  rw [integG_eq, integG_eq]
  have pe : PEq (mpMul (renP (renV (2 * G.N * G.N) (sg H a0 a1 a2 a3)) F) (mpPow (wilsonSumG G H) j))
      (renP (renV (2 * G.N * G.N) (sg H a0 a1 a2 a3)) (mpMul F (mpPow (wilsonSumG G H) j))) := fun ρ => by
    rw [evP_mul, ev_renP, ev_renP, evP_mul,
      ZShift.pow_congr ρ (fun v => ρ (renV (2 * G.N * G.N) (sg H a0 a1 a2 a3) v)) _ (W_tr G hN H a0 a1 a2 a3 ρ).symm j]
  rw [integN_peq G h hh _ _ _ pe]
  exact integN_ren G h (nLinks H) (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos 1) hN) hN) _ _ _ (permD H a0 a1 a2 a3 hH) (isRen _ _) _

include hh in
/-- **the truncated Wilson integrals are invariant under all translations** -/
theorem zng_tr (hN : 0 < G.N) (H : Nat) (hH : 0 < 2 * H) (a0 a1 a2 a3 : Nat) (β : Q) (F : MP) (N : Nat) :
    ZNG G h H β (renP (renV (2 * G.N * G.N) (sg H a0 a1 a2 a3)) F) N = ZNG G h H β F N := by
  unfold ZNG
  rw [WilsonMatch.sumTo_sumR, WilsonMatch.sumTo_sumR]
  refine ExpProdE.sumR_ext ratR _ _ (fun j => ?_) (N + 1)
  show mulQ _ (integG G h H (mpMul (renP (renV (2 * G.N * G.N) (sg H a0 a1 a2 a3)) F) (mpPow (wilsonSumG G H) j))) =
    mulQ _ (integG G h H (mpMul F (mpPow (wilsonSumG G H) j)))
  rw [integ_tr G h hh hN H hH a0 a1 a2 a3 F j]

include hh in
/-- **all plaquettes of one plane have the same integral** -/
theorem zng_plaq (hN : 0 < G.N) (H i0 i1 i2 i3 : Nat) (h0 : i0 < 2 * H) (h1 : i1 < 2 * H) (h2 : i2 < 2 * H) (h3 : i3 < 2 * H) (pl : Dir × Dir)
    (β : Q) (N : Nat) : ZNG G h H β (wx G.N (qd H (site H i0 i1 i2 i3) pl)) N = ZNG G h H β (wx G.N (qd H (site H 0 0 0 0) pl)) N := by
  have hH : 0 < 2 * H := Nat.lt_of_le_of_lt (Nat.zero_le i0) h0
  rw [← zng_tr G h hh hN H hH i0 i1 i2 i3 β (wx G.N (qd H (site H 0 0 0 0) pl)) N]
  refine PlaqShift.zng_peq G h hh H β _ _ (fun ρ => ?_) N
  rw [ev_renP, w_val G.N hN, ← quad_map H i0 i1 i2 i3 0 0 0 0 hH hH hH hH pl, rot_zero H i0 h0, rot_zero H i1 h1, rot_zero H i2 h2, rot_zero H i3 h3]

end

end TransLink

#print axioms TransLink.rot_nxt
#print axioms TransLink.sum_rot
#print axioms TransLink.mapD_idx
#print axioms TransLink.permD
#print axioms TransLink.w_val
#print axioms TransLink.quad_map
#print axioms TransLink.W_tr
#print axioms TransLink.zng_tr
#print axioms TransLink.zng_plaq
