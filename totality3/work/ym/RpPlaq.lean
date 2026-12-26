/-
  ym/RpPlaq — T45, CL1-a4: the reflection of ym/RpBox on the signed plaquette sums Y(c) = β Σ_{z,p} c(z,p) w_{z,p} of the box.
    sl, sl_swap, sts_refl   sums over lists; the sum over the sites does not change under z ↦ rz k μ z
    W_refl       w_{z,p} at the reflected point is w at the reflected plaquette: x_0 ↦ −x_0 − 1 if p contains the direction 0, else −x_0
    refl_Y       **θ Y(c) = Y(c ∘ τ)**, τ the reflection of the plaquettes
    vars_w       the variables of w_p are those of its four links
  Every gauge group.  Lean 4 core only, no axioms.
-/
import ym.RpBox
import ym.RevSum
import ym.MirrorTr
import ym.LatVars

namespace RpPlaq

open YMChain hiding Site sites up planes tsh
open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP PlaqAlg PlaqEv PlaqRefl WilsonMatch PlaqW
  TwistBox LinkGauge RpBox RpPair ThetaDep LatVars

/-! ## sums over lists -/

def sl {A : Type} (f : A → Q) : List A → Q
  | [] => ratR.zero
  | a :: l => ratR.add (f a) (sl f l)

theorem sl_ext {A : Type} (f g : A → Q) : ∀ l : List A, (∀ a, a ∈ l → f a = g a) → sl f l = sl g l
  | [], _ => rfl
  | a :: l, h => by
    show ratR.add (f a) (sl f l) = ratR.add (g a) (sl g l)
    rw [h a (List.Mem.head _), sl_ext f g l (fun b hb => h b (List.Mem.tail _ hb))]

theorem sl_app {A : Type} (f : A → Q) : ∀ l m : List A, sl f (l ++ m) = ratR.add (sl f l) (sl f m)
  | [], m => by
    show sl f m = ratR.add ratR.zero (sl f m)
    lib_ring
  | a :: l, m => by
    show ratR.add (f a) (sl f (l ++ m)) = ratR.add (ratR.add (f a) (sl f l)) (sl f m)
    rw [sl_app f l m]
    lib_ring

theorem sl_fm {A B : Type} (f : B → Q) (g : A → List B) : ∀ l : List A, sl f (fm g l) = sl (fun a => sl f (g a)) l
  | [] => rfl
  | a :: l => by
    show sl f (g a ++ fm g l) = ratR.add (sl f (g a)) (sl (fun a => sl f (g a)) l)
    rw [sl_app, sl_fm f g l]

theorem sl_one {A : Type} (f : A → Q) (a : A) : sl f [a] = f a := by
  show ratR.add (f a) ratR.zero = f a
  lib_ring

theorem sl_add {A : Type} (f g : A → Q) : ∀ l : List A, sl (fun a => ratR.add (f a) (g a)) l = ratR.add (sl f l) (sl g l)
  | [] => by
    show ratR.zero = ratR.add ratR.zero ratR.zero
    lib_ring
  | a :: l => by
    show ratR.add (ratR.add (f a) (g a)) (sl (fun a => ratR.add (f a) (g a)) l) = ratR.add (ratR.add (f a) (sl f l)) (ratR.add (g a) (sl g l))
    rw [sl_add f g l]
    lib_ring

theorem sl_zero {A : Type} : ∀ l : List A, sl (fun _ => ratR.zero) l = ratR.zero
  | [] => rfl
  | _ :: l => by
    show ratR.add ratR.zero (sl (fun _ => ratR.zero) l) = ratR.zero
    rw [sl_zero l]
    lib_ring

theorem sl_swap {A B : Type} (f : A → B → Q) (m : List B) : ∀ l : List A, sl (fun a => sl (fun b => f a b) m) l = sl (fun b => sl (fun a => f a b) l) m
  | [] => (sl_zero m).symm
  | a :: l => by
    show ratR.add (sl (fun b => f a b) m) (sl (fun a => sl (fun b => f a b) m) l) = sl (fun b => ratR.add (f a b) (sl (fun a => f a b) l)) m
    rw [sl_swap f m l, sl_add]

theorem sl_rg (f : Nat → Q) : ∀ n, sl f (rg n) = ExpProdE.sumR ratR f n
  | 0 => rfl
  | n + 1 => by
    show ratR.add (f n) (sl f (rg n)) = ratR.add (ExpProdE.sumR ratR f n) (f n)
    rw [sl_rg f n]
    lib_ring

theorem sum_re (s : Nat) (g : Nat → Q) : sl (fun x => g (re s x)) (rg s) = sl g (rg s) := by
  rw [sl_rg, sl_rg]
  exact RevSum.sumR_rev s _ _ (fun k m e => congrArg g (re_eq s k m (by rw [← e]; lib_nat)))

theorem sum_inc (g : Nat → Q) : ∀ s, sl (fun x => g (inc s x)) (rg s) = sl g (rg s)
  | 0 => rfl
  | n + 1 => by
    rw [sl_rg, sl_rg, ExpProdE.sumR_split ratR g n]
    show ratR.add (ExpProdE.sumR ratR (fun x => g (inc (n + 1) x)) n) (g (inc (n + 1) n)) = _
    rw [TransLink.sum_lt (fun x => g (inc (n + 1) x)) (fun x => g (x + 1)) n (fun i h => congrArg g (ite_eq_right (fun e => by
        rw [Nat.succ.inj e] at h
        exact Nat.lt_irrefl n h))), show inc (n + 1) n = 0 from ite_eq_left rfl]
    lib_ring

theorem sum_rc (s μ : Nat) (g : Nat → Q) : sl (fun x => g (rc s μ x)) (rg s) = sl g (rg s) := by
  unfold rc
  cases Nat.beq μ 0 with
  | true => exact sum_re s g
  | false => exact (sum_re s (fun x => g (inc s x))).trans (sum_inc g s)

/-- the sites with x_0 = a -/
def inner (k a : Nat) : List St := fm (fun b => fm (fun c => fm (fun d => [(a, b, c, d)]) (rg (2 ^ (k + 1)))) (rg (2 ^ k))) (rg (2 ^ k))

theorem inner_val (k a : Nat) (g : St → Q) :
    sl g (inner k a) = sl (fun b => sl (fun c => sl (fun d => g (a, b, c, d)) (rg (2 ^ (k + 1)))) (rg (2 ^ k))) (rg (2 ^ k)) :=
  (sl_fm _ _ _).trans (sl_ext _ _ _ (fun _ _ => (sl_fm _ _ _).trans (sl_ext _ _ _ (fun _ _ => (sl_fm _ _ _).trans (sl_ext _ _ _ (fun _ _ => sl_one _ _))))))

theorem sts_val (k : Nat) (g : St → Q) : sl g (sts k) = sl (fun a => sl g (inner k a)) (rg (2 ^ k)) := sl_fm g (inner k) (rg (2 ^ k))

/-- **the sum over the sites does not change under the reflection** -/
theorem sts_refl (k μ : Nat) (g : St → Q) : sl (fun z => g (rz k μ z)) (sts k) = sl g (sts k) := by
  rw [sts_val, sts_val]
  refine (sl_ext _ _ _ (fun a _ => ?_)).trans (sum_rc (2 ^ k) μ (fun a => sl g (inner k a)))
  rw [inner_val]
  exact (inner_val k (rc (2 ^ k) μ a) g).symm

/-! ## the plaquette sums -/

/-- the value of w at the plaquette (z,p) -/
def Wv (N k : Nat) (ρ : Nat → Q) (z : St) (p : Nat × Nat) : Q :=
  evP ρ (wM N (idx k z p.1) (idx k (up k z p.1) p.2) (idx k (up k z p.2) p.1) (idx k z p.2))

theorem ev_YLs (N : Nat) (β : Q) (ρ : Nat → Q) : ∀ L : List (Q × Nat × Nat × Nat × Nat),
    evP ρ (YL N β L) = ratR.mul β (sl (fun e => ratR.mul e.1 (evP ρ (wM N e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2))) L)
  | [] => by
    show evP ρ (mpC ratR.zero) = ratR.mul β ratR.zero
    rw [evP_C]
    lib_ring
  | e :: r => by
    show evP ρ (mpAdd (mpMul (mpC (ratR.mul β e.1)) (wM N e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2)) (YL N β r)) =
      ratR.mul β (ratR.add (ratR.mul e.1 (evP ρ (wM N e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2))) (sl _ r))
    rw [LinkW.eA, LinkW.eM, evP_C, ev_YLs N β ρ r]
    lib_ring

/-- the sum Σ_{z,p} f(z,p) over the box -/
def SS (k : Nat) (f : St → Nat × Nat → Q) : Q := sl (fun z => sl (fun p => f z p) pls) (sts k)

theorem SS_ext (k : Nat) (f g : St → Nat × Nat → Q) (h : ∀ z p, InB k z → p ∈ pls → f z p = g z p) : SS k f = SS k g :=
  sl_ext _ _ _ (fun z hz => sl_ext _ _ _ (fun p hp => h z p (sts_in k z hz) hp))

theorem SS_add (k : Nat) (f g : St → Nat × Nat → Q) : SS k (fun z p => ratR.add (f z p) (g z p)) = ratR.add (SS k f) (SS k g) :=
  (sl_ext _ _ _ (fun _ _ => sl_add _ _ _)).trans (sl_add _ _ _)

theorem SS_refl (k : Nat) (f : St → Nat × Nat → Q) : SS k (fun z p => f (rz k p.1 z) p) = SS k f :=
  (sl_swap (fun (z : St) (p : Nat × Nat) => f (rz k p.1 z) p) pls (sts k)).trans
    ((sl_ext _ _ _ (fun (p : Nat × Nat) _ => sts_refl k p.1 (fun z => f z p))).trans (sl_swap f pls (sts k)).symm)

theorem ev_YS (N k : Nat) (β : Q) (ρ : Nat → Q) (c : St → Nat × Nat → Q) :
    evP ρ (YL N β (plqS c k)) = ratR.mul β (SS k (fun z p => ratR.mul (c z p) (Wv N k ρ z p))) := by
  rw [ev_YLs]
  unfold plqS SS
  rw [sl_fm]
  refine congrArg (ratR.mul β) (sl_ext _ _ _ (fun z _ => ?_))
  rw [sl_fm]
  exact sl_ext _ _ _ (fun p _ => sl_one _ _)

/-! ## the action of the reflection on a plaquette -/

/-- the matrix of link d -/
def LK (N : Nat) (ρ : Nat → Q) (d : Nat) : CQ := evCM ρ (cmVar N (d * (2 * N * N)))

theorem wv (N : Nat) (hN : 0 < N) (ρ : Nat → Q) (a b c d : Nat) :
    evP ρ (wM N a b c d) = ratR.mul (qdiv oneQ (qN N)) (rtr N (plaqQ N (LK N ρ a) (LK N ρ b) (LK N ρ c) (LK N ρ d))) := by
  have e := wM_ev N hN ρ (a, b, c, d)
  have e0 : evP ρ (rq N (a, b, c, d)) = rtr N (plaqQ N (LK N ρ a) (LK N ρ b) (LK N ρ c) (LK N ρ d)) := by
    show evP ρ (reTr N (plaqCM N (cmVar N (a * (2 * N * N))) (cmVar N (b * (2 * N * N))) (cmVar N (c * (2 * N * N))) (cmVar N (d * (2 * N * N))))) = _
    rw [ev_plaq]
    rfl
  rw [e0] at e
  exact e

/-- the reflected point -/
def pb (N k : Nat) (ρ : Nat → Q) : Nat → Q := pt N (nL k) (σb k) (stb k) ρ

theorem lk0 (N k : Nat) (ρ : Nat → Q) (z : St) (h : InB k z) (i j : Nat) (hi : i < N) (hj : j < N) :
    LK N (pb N k ρ) (idx k z 0) i j = qStar (LK N ρ (idx k (rz k 0 z) 0)) i j := by
  have a := lk_sR N (nL k) (σb k) (stb k) ρ (idx k z 0) (by
    rw [σ_idx k z 0 h (by decide)]
    exact idx_lt k _ 0 (rz_in k 0 z h) (by decide)) i j hi hj
  rw [σ_idx k z 0 h (by decide), st_idx k _ 0 (rz_in k 0 z h) (by decide)] at a
  exact a

theorem lk1 (N k : Nat) (ρ : Nat → Q) (z : St) (ν : Nat) (h : InB k z) (hν : ν < 4) (hb : Nat.beq ν 0 = false) (i j : Nat) (hi : i < N) (hj : j < N) :
    LK N (pb N k ρ) (idx k z ν) i j = LK N ρ (idx k (rz k ν z) ν) i j := by
  have a := lk_sR N (nL k) (σb k) (stb k) ρ (idx k z ν) (by
    rw [σ_idx k z ν h hν]
    exact idx_lt k _ ν (rz_in k ν z h) hν) i j hi hj
  rw [σ_idx k z ν h hν, st_idx k _ ν (rz_in k ν z h) hν, hb] at a
  exact a

theorem mirr (N : Nat) (a b c d : CQ) : rtr N (plaqQ N (qStar a) d (qStar c) b) = rtr N (plaqQ N a b c d) := by
  refine Eq.trans ?_ (MirrorTr.mirror_tr N a b c d)
  refine MirrorTr.rtr_congr N _ _ (fun i j => ?_)
  refine MirrorTr.qMul_congrL N _ _ _ (fun i j => ?_) i j
  exact MirrorTr.qMul_congrR N _ _ _ (fun i j => TrCyc.qStar_star c i j) i j

/-- a plaquette in a plane (0,ν) -/
theorem W_t (N : Nat) (hN : 0 < N) (k : Nat) (ρ : Nat → Q) (z : St) (h : InB k z) (ν : Nat) (hν : ν < 4) (hb : Nat.beq ν 0 = false)
    (e2 : rz k ν (up k z 0) = rz k 0 z) (e3 : rz k 0 (up k z ν) = up k (rz k 0 z) ν) (e4 : rz k ν z = up k (rz k 0 z) 0) :
    Wv N k (pb N k ρ) z (0, ν) = Wv N k ρ (rz k 0 z) (0, ν) := by
  show evP _ (wM N (idx k z 0) (idx k (up k z 0) ν) (idx k (up k z ν) 0) (idx k z ν)) =
    evP ρ (wM N (idx k (rz k 0 z) 0) (idx k (up k (rz k 0 z) 0) ν) (idx k (up k (rz k 0 z) ν) 0) (idx k (rz k 0 z) ν))
  rw [wv N hN, wv N hN]
  have a2 := lk1 N k ρ (up k z 0) ν (up_in k z h 0) hν hb
  have a3 := lk0 N k ρ (up k z ν) (up_in k z h ν)
  have a4 := lk1 N k ρ z ν h hν hb
  rw [e2] at a2
  rw [e3] at a3
  rw [e4] at a4
  rw [rtr_congrB N _ _ (plaqQ_congrB N _ _ _ _ _ _ _ _ (lk0 N k ρ z h) a2 a3 a4), mirr]

/-- a plaquette in a plane without the direction 0 -/
theorem W_s (N : Nat) (hN : 0 < N) (k : Nat) (ρ : Nat → Q) (z : St) (h : InB k z) (μ ν : Nat) (hμ : μ < 4) (hν : ν < 4)
    (bμ : Nat.beq μ 0 = false) (bν : Nat.beq ν 0 = false)
    (e2 : rz k ν (up k z μ) = up k (rz k μ z) μ) (e3 : rz k μ (up k z ν) = up k (rz k μ z) ν) (e4 : rz k ν z = rz k μ z) :
    Wv N k (pb N k ρ) z (μ, ν) = Wv N k ρ (rz k μ z) (μ, ν) := by
  show evP _ (wM N (idx k z μ) (idx k (up k z μ) ν) (idx k (up k z ν) μ) (idx k z ν)) =
    evP ρ (wM N (idx k (rz k μ z) μ) (idx k (up k (rz k μ z) μ) ν) (idx k (up k (rz k μ z) ν) μ) (idx k (rz k μ z) ν))
  rw [wv N hN, wv N hN]
  have a2 := lk1 N k ρ (up k z μ) ν (up_in k z h μ) hν bν
  have a3 := lk1 N k ρ (up k z ν) μ (up_in k z h ν) hμ bμ
  have a4 := lk1 N k ρ z ν h hν bν
  rw [e2] at a2
  rw [e3] at a3
  rw [e4] at a4
  rw [rtr_congrB N _ _ (plaqQ_congrB N _ _ _ _ _ _ _ _ (lk1 N k ρ z μ h hμ bμ) a2 a3 a4)]

/-- a property of the six planes -/
theorem pls_all (P : Nat × Nat → Prop) (h1 : P (0, 1)) (h2 : P (0, 2)) (h3 : P (0, 3)) (h4 : P (1, 2)) (h5 : P (1, 3)) (h6 : P (2, 3)) :
    ∀ p, p ∈ pls → P p := fun p h => by
  cases h with
  | head => exact h1
  | tail _ h => cases h with
    | head => exact h2
    | tail _ h => cases h with
      | head => exact h3
      | tail _ h => cases h with
        | head => exact h4
        | tail _ h => cases h with
          | head => exact h5
          | tail _ h => cases h with
            | head => exact h6
            | tail _ h => nomatch h

/-- **w at the reflected point** -/
theorem W_refl (N : Nat) (hN : 0 < N) (k : Nat) (ρ : Nat → Q) (z : St) (h : InB k z) (p : Nat × Nat) (hp : p ∈ pls) :
    Wv N k (pb N k ρ) z p = Wv N k ρ (rz k p.1 z) p := by
  have i : (ne (2 ^ k) (inc (2 ^ k) z.1), z.2) = ((re (2 ^ k) z.1, z.2) : St) := by rw [ne_inc _ _ h.1]
  exact pls_all (fun p => Wv N k (pb N k ρ) z p = Wv N k ρ (rz k p.1 z) p)
    (W_t N hN k ρ z h 1 (by decide) rfl i rfl rfl) (W_t N hN k ρ z h 2 (by decide) rfl i rfl rfl) (W_t N hN k ρ z h 3 (by decide) rfl i rfl rfl)
    (W_s N hN k ρ z h 1 2 (by decide) (by decide) rfl rfl rfl rfl rfl) (W_s N hN k ρ z h 1 3 (by decide) (by decide) rfl rfl rfl rfl rfl)
    (W_s N hN k ρ z h 2 3 (by decide) (by decide) rfl rfl rfl rfl rfl) p hp

theorem rz_rz (k μ : Nat) (z : St) (h : InB k z) : rz k μ (rz k μ z) = z := by
  show (rc (2 ^ k) μ (rc (2 ^ k) μ z.1), z.2) = z
  rw [rc_rc _ μ _ h.1]

/-- **the reflection of a plaquette sum** -/
theorem refl_Y (N : Nat) (hN : 0 < N) (k : Nat) (β : Q) (c c' : St → Nat × Nat → Q)
    (e : ∀ z p, InB k z → p ∈ pls → c' z p = c (rz k p.1 z) p) :
    PEq (YL N β (plqS c' k)) (subst (sR N (nL k) (σb k) (stb k)) (YL N β (plqS c k))) := fun ρ => by
  rw [ev_sR]
  show _ = evP (pb N k ρ) _
  rw [ev_YS, ev_YS, ← SS_refl k (fun z p => ratR.mul (c' z p) (Wv N k ρ z p))]
  refine congrArg (ratR.mul β) (SS_ext k _ _ (fun z p hz hp => ?_))
  rw [e _ p (rz_in k p.1 z hz) hp, rz_rz k p.1 z hz, W_refl N hN k ρ z hz p hp]

/-! ## the variables of a plaquette -/

theorem vars_w (B : Nat) (N : Nat) (hB : B = 2 * N * N) (q : Nat → Bool) (a b c d : Nat) (ha : q a = true) (hb : q b = true) (hc : q c = true) (hd : q d = true) :
    On B q (wM N a b c d) := by
  have v : ∀ a, q a = true → CMOK (fun v => ∃ d r, r < B ∧ v = d * B + r ∧ q d = true) N (cmVar N (a * (2 * N * N))) := fun a ha =>
    cm_var _ N a (fun r hr => ⟨a, r, by rw [hB]; exact hr, by rw [hB], ha⟩)
  have r : On B q (reTr N (plaqCM N (cmVar N (a * (2 * N * N))) (cmVar N (b * (2 * N * N))) (cmVar N (c * (2 * N * N))) (cmVar N (d * (2 * N * N))))) :=
    vars_reTr _ N _ (cm_plaq _ N _ _ _ _ (v a ha) (v b hb) (v c hc) (v d hd))
  exact vars_mul _ _ _ (fun t ht u hu => by
    change t ∈ [(invQ (ratR.add (nQ N) (nQ N)), ([] : List Nat))] at ht
    cases ht with
    | head => exact nomatch hu
    | tail _ k => exact nomatch k) (vars_app _ _ _ r r)

end RpPlaq

#print axioms RpPlaq.sts_refl
#print axioms RpPlaq.ev_YS
#print axioms RpPlaq.W_refl
#print axioms RpPlaq.refl_Y
#print axioms RpPlaq.vars_w
