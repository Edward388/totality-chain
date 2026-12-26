/-
  ym/LinkW — T45C, UV2 step (b): the link weight w = (1 + Re tr U / N) / 2 for every gauge group G of N × N matrices.
    fro_p1      ‖A + 1‖² = 2N + 2 Re tr A + the unitarity defect of A
    w0, wL      the weight as a polynomial of one matrix, and on the link b
    ev_wL       its value (2N + 2 Re tr U_b) / (4N)
    cert_wL     **0 ≤ w and w ≤ 1 are certified**
    at_wL       the weight depends on its link only
    cert_pw     1 − (w^k)² is certified
    int_q       ∫ (w_l^k)² and ∫ (w_l^k)² (1 − w_l) over the box are the integrals over the group
    tri_w       **8 Σ_{l ∈ p} (1 − w_l) − (1 − w_p) is certified**
  Lean 4 core only, no axioms.
-/
import ym.LinkTri
import ym.OneLink
import ym.PeakZ
import ym.PlaqW

namespace LinkW

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem PlaqAlg PlaqUnit PlaqCert PlaqW LinkTri Open.YangMillsC.RatORing LinkIntegral SU2Char

theorem eA (ρ : Nat → Q) (p q : MP) : evP ρ (mpAdd p q) = ratR.add (evP ρ p) (evP ρ q) := evP_add ρ p q
theorem eM (ρ : Nat → Q) (p q : MP) : evP ρ (mpMul p q) = ratR.mul (evP ρ p) (evP ρ q) := evP_mul ρ p q
theorem eN (ρ : Nat → Q) (p : MP) : evP ρ (mpNeg p) = ratR.neg (evP ρ p) := evP_neg ρ p
theorem eB (ρ : Nat → Q) (p q : MP) : evP ρ (mpSub p q) = ratR.add (evP ρ p) (ratR.neg (evP ρ q)) := evP_sub ρ p q

/-- A + 1 -/
def p1 (A : CQ) : CQ := fun i j => (ratR.add (A i j).1 (dl i j), (A i j).2)

theorem fro_p1 (N : Nat) (A : CQ) : fro N (p1 A) =
    ratR.add (ratR.add (ratR.add (nQ N) (nQ N)) (ratR.add (rtr N A) (rtr N A))) (sQ N (fun k => dgB N A k)) := by
  have e : fro N (p1 A) = ratR.add (fro N A) (sQ N (fun k => sQ N (fun l => ratR.mul (dl k l) (ratR.add (dl k l) (ratR.add (A k l).1 (A k l).1))))) := by
    show sQ N (fun i => sQ N (fun j => nsq (p1 A i j))) = ratR.add (sQ N (fun i => sQ N (fun j => nsq (A i j)))) _
    rw [← sQ_add2]
    refine sQ_ext N _ _ (fun i => sQ_ext N _ _ (fun j => ?_))
    show ratR.add (ratR.mul (ratR.add (A i j).1 (dl i j)) (ratR.add (A i j).1 (dl i j))) (ratR.mul (A i j).2 (A i j).2)
      = ratR.add (ratR.add (ratR.mul (A i j).1 (A i j).1) (ratR.mul (A i j).2 (A i j).2)) _
    generalize dl i j = z
    generalize (A i j).1 = a
    generalize (A i j).2 = b
    lib_ring
  have d : sQ N (fun k => ratR.add (dl k k) (ratR.add (A k k).1 (A k k).1)) = ratR.add (nQ N) (ratR.add (rtr N A) (rtr N A)) := by
    rw [sQ_ext N _ (fun k => ratR.add ratR.one (ratR.add (A k k).1 (A k k).1)) (fun k => by rw [PlaqAlg.dl_self]), sQ_add, sQ_add]
    rfl
  rw [e, sQ_diag N (fun k l => ratR.add (dl k l) (ratR.add (A k l).1 (A k l).1)), d, fro_dg]
  generalize sQ N (fun k => dgB N A k) = x
  generalize nQ N = n
  generalize rtr N A = t
  lib_ring

/-! ## the weight -/

def ki (N : Nat) : Q := invQ (four (nQ N))

theorem four_ne (N : Nat) (hN : 0 < N) : four (nQ N) ≠ ratR.zero := fun e => by
  have h2 := two_nQ_ne N hN
  have nn := add_nn (nQ_nn N) (nQ_nn N)
  apply h2
  refine ratO.le_antisymm _ _ ?_ nn
  have a := ratO.add_le_add _ _ _ _ (ratO.le_refl (ratR.add (nQ N) (nQ N))) nn
  rw [show ratR.add (ratR.add (nQ N) (nQ N)) (ratR.add (nQ N) (nQ N)) = ratR.zero from e,
    show ratR.add (ratR.add (nQ N) (nQ N)) ratR.zero = ratR.add (nQ N) (nQ N) from by lib_ring] at a
  exact a

theorem four_nn (x : Q) (h : ratO.le ratR.zero x) : ratO.le ratR.zero (four x) := add_nn (add_nn h h) (add_nn h h)

theorem ki_nn (N : Nat) (hN : 0 < N) : ratO.le ratR.zero (ki N) := inv_nn _ (four_nn _ (nQ_nn N)) (four_ne N hN)

theorem ki_mul (N : Nat) (hN : 0 < N) : ratR.mul (ki N) (four (nQ N)) = ratR.one :=
  (ratR.mul_comm _ _).trans (mul_invQ _ (four_ne N hN))

/-- the weight as a polynomial of one matrix -/
def w0 (N : Nat) : MP :=
  mpMul (mpC (ki N)) (mpAdd (mpC (ratR.add (nQ N) (nQ N))) (mpAdd (rtrM N (cmVar N 0)) (rtrM N (cmVar N 0))))

/-- the weight of the link b -/
def wL (N b : Nat) : MP := OneLink.up N b (w0 N)

theorem ev_rt (ρ : Nat → Q) (N b : Nat) : evP (fun v => ρ (b * (2 * N * N) + v)) (rtrM N (cmVar N 0)) = rtr N (Lv ρ N b) :=
  (evP_sumR _ _ N).trans (sQ_ext N _ _ (fun i => by
    show evP (fun v => ρ (b * (2 * N * N) + v)) (mpV (0 + 2 * (i * N + i))) = evP ρ (mpV (b * (2 * N * N) + 2 * (i * N + i)))
    rw [evP_V, evP_V, Nat.zero_add]))

theorem ev_wL (ρ : Nat → Q) (N b : Nat) : evP ρ (wL N b) =
    ratR.mul (ki N) (ratR.add (ratR.add (nQ N) (nQ N)) (ratR.add (rtr N (Lv ρ N b)) (rtr N (Lv ρ N b)))) := by
  unfold wL OneLink.up
  rw [OneLink.evP_up]
  unfold w0
  rw [evP_mul, evP_C, evP_add, evP_C, evP_add, ev_rt]
  rfl

theorem only_vl : ∀ N, MPIdent.VarsLt (2 * N * N) (w0 N) := fun N =>
  have r : MPIdent.VarsLt (2 * N * N) (rtrM N (cmVar N 0)) := vl_sumR _ N (fun i hi => (vl_var N i i hi hi).1)
  MPIdent.vl_mul (MPIdent.vl_app (MPIdent.vl_C _ _) (MPIdent.vl_app r r)) (MPIdent.vl_C _ _)

/-- the powers of the weight -/
def w0p (N : Nat) : Nat → MP
  | 0 => mpC oneQ
  | n + 1 => mpMul (w0p N n) (w0 N)

theorem vl_w0p (N : Nat) : ∀ n, MPIdent.VarsLt (2 * N * N) (w0p N n)
  | 0 => MPIdent.vl_C _ _
  | n + 1 => MPIdent.vl_mul (only_vl N) (vl_w0p N n)

theorem ev_w0p (ρ : Nat → Q) (N : Nat) : ∀ n, evP ρ (w0p N n) = pwR ratR (evP ρ (w0 N)) n
  | 0 => evP_C ρ oneQ
  | n + 1 => by
    show evP ρ (mpMul (w0p N n) (w0 N)) = ratR.mul (pwR ratR (evP ρ (w0 N)) n) (evP ρ (w0 N))
    rw [evP_mul, ev_w0p ρ N n]
    rfl

/-! ## the squares -/

def pM1 (N b : Nat) : CM := fun i j => (mpAdd (linkV N b i j).1 (mpC (dl i j)), (linkV N b i j).2)

theorem ev_pM1 (ρ : Nat → Q) (N b i j : Nat) : evCM ρ (pM1 N b) i j = p1 (Lv ρ N b) i j := by
  show (evP ρ (mpAdd (linkV N b i j).1 (mpC (dl i j))), evP ρ (linkV N b i j).2) = (_, _)
  rw [evP_add, evP_C]
  rfl

def froC (N : Nat) (A : CM) : MP := sumR (fun i => sumR (fun j => mpAdd (mpMul (A i j).1 (A i j).1) (mpMul (A i j).2 (A i j).2)) N) N

theorem ev_froC (ρ : Nat → Q) (N : Nat) (A : CM) (X : CQ) (h : ∀ i j, evCM ρ A i j = X i j) : evP ρ (froC N A) = fro N X :=
  (evP_sumR ρ _ N).trans (sQ_ext N _ _ (fun i => (evP_sumR ρ _ N).trans (sQ_ext N _ _ (fun j => by
    have e1 : evP ρ (A i j).1 = (X i j).1 := congrArg Prod.fst (h i j)
    have e2 : evP ρ (A i j).2 = (X i j).2 := congrArg Prod.snd (h i j)
    show evP ρ (mpAdd (mpMul (A i j).1 (A i j).1) (mpMul (A i j).2 (A i j).2)) = nsq (X i j)
    rw [evP_add, evP_mul, evP_mul, e1, e2]
    rfl))))

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h) (n : Nat)

theorem cert_froC (A : CM) : (HaarGenE.haarGen G h hh n).Cert (froC G.N A) :=
  cert_sumR G h hh n _ (fun _ => cert_sumR G h hh n _ (fun _ => (HaarGenE.haarGen G h hh n).cert_add _ _
    ((HaarGenE.haarGen G h hh n).cert_sq _) ((HaarGenE.haarGen G h hh n).cert_sq _)) G.N) G.N

/-- **0 ≤ w and w ≤ 1** -/
theorem cert_wL (hN : 0 < G.N) (b : Nat) (hb : b < n) : (HaarGenE.haarGen G h hh n).Cert (wL G.N b) ∧
    (HaarGenE.haarGen G h hh n).Cert (PeakProd.cm ratR ratO (HaarGenE.haarGen G h hh n) (wL G.N b)) := by
  have hk := ki_mul G.N hN
  have cd := cert_ideal G h hh n _ (ideal_neg G n _ (ideal_dSC G n b hb))
  have ck := (HaarGenE.haarGen G h hh n).cert_const _ (ki_nn G.N hN)
  constructor
  · refine (HaarGenE.haarGen G h hh n).cert_ext (mpMul (mpC (ki G.N)) (mpAdd (froC G.N (pM1 G.N b)) (mpNeg (dSC G.N b)))) _ (fun y => ?_)
      ((HaarGenE.haarGen G h hh n).cert_mul _ _ ck ((HaarGenE.haarGen G h hh n).cert_add _ _ (cert_froC G h hh n _) cd))
    show evP (HaarGenI.valOf (2 * G.N * G.N) y) _ = evP (HaarGenI.valOf (2 * G.N * G.N) y) _
    generalize HaarGenI.valOf (2 * G.N * G.N) y = ρ
    rw [ev_wL, eM, evP_C, eA, eN, ev_dSC, ev_froC ρ G.N _ _ (ev_pM1 ρ G.N b), fro_p1]
    unfold dS
    generalize sQ G.N (fun k => dgB G.N (Lv ρ G.N b) k) = d
    generalize rtr G.N (Lv ρ G.N b) = t
    generalize nQ G.N = n'
    generalize ki G.N = k
    show ratR.mul k (ratR.add (ratR.add (ratR.add (ratR.add n' n') (ratR.add t t)) d) (ratR.neg d)) = _
    lib_ring
  · refine (HaarGenE.haarGen G h hh n).cert_ext (mpMul (mpC (ki G.N)) (mpAdd (froC G.N (lM G.N b)) (mpNeg (dSC G.N b)))) _ (fun y => ?_)
      ((HaarGenE.haarGen G h hh n).cert_mul _ _ ck ((HaarGenE.haarGen G h hh n).cert_add _ _ (cert_froC G h hh n _) cd))
    refine Eq.trans ?_ (PeakProd.ev_cm ratR ratO (HaarGenE.haarGen G h hh n) (wL G.N b) y).symm
    show evP (HaarGenI.valOf (2 * G.N * G.N) y) _ = ratR.add ratR.one (ratR.neg (evP (HaarGenI.valOf (2 * G.N * G.N) y) _))
    generalize HaarGenI.valOf (2 * G.N * G.N) y = ρ
    rw [ev_wL, eM, evP_C, eA, eN, ev_dSC, ev_froC ρ G.N _ _ (ev_lM ρ G.N b), fro_m1, ← hk]
    unfold dS four
    generalize sQ G.N (fun k => dgB G.N (Lv ρ G.N b) k) = d
    generalize rtr G.N (Lv ρ G.N b) = t
    generalize nQ G.N = n'
    generalize ki G.N = k
    show ratR.mul k (ratR.add (ratR.add (ratR.add (ratR.add n' n') (ratR.neg (ratR.add t t))) d) (ratR.neg d)) = _
    lib_ring

theorem at_wL (b : Nat) : PeakProd.At b ((HaarGenE.haarGen G h hh n).ev (wL G.N b)) := fun c c' e => by
  show HaarGenI.evC G.N (OneLink.up G.N b (w0 G.N)) c = HaarGenI.evC G.N (OneLink.up G.N b (w0 G.N)) c'
  rw [OneLink.ev_up _ _ _ (only_of_vl _ _ (only_vl G.N)), OneLink.ev_up _ _ _ (only_of_vl _ _ (only_vl G.N)), OneLink.at_of b c c' e]

/-- the peaked factor w^k of the link b -/
def qL (k b : Nat) : MP := JensenHaar.pwH ratR ratO (HaarGenE.haarGen G h hh n) (wL G.N b) k

theorem ev_qL (k b : Nat) (c : List (Nat → Q)) : HaarGenI.evC G.N (qL G h hh n k b) c = pwR ratR (evP (OneLink.atLink c b) (w0 G.N)) k := by
  rw [← OneLink.ev_up G.N b (w0 G.N) (only_of_vl _ _ (only_vl G.N)) c]
  exact JensenHaar.ev_pw ratR ratO (HaarGenE.haarGen G h hh n) (wL G.N b) c k

theorem at_qL (k b : Nat) : PeakProd.At b ((HaarGenE.haarGen G h hh n).ev (qL G h hh n k b)) := fun c c' e => by
  show HaarGenI.evC G.N (qL G h hh n k b) c = HaarGenI.evC G.N (qL G h hh n k b) c'
  rw [ev_qL, ev_qL, OneLink.at_of b c c' e]

/-- 1 − x y is certified when 1 − x, x and 1 − y are -/
theorem cert_mul1 (x y : MP) (hx : (HaarGenE.haarGen G h hh n).Cert x)
    (h1 : (HaarGenE.haarGen G h hh n).Cert (PeakProd.cm ratR ratO (HaarGenE.haarGen G h hh n) x))
    (h2 : (HaarGenE.haarGen G h hh n).Cert (PeakProd.cm ratR ratO (HaarGenE.haarGen G h hh n) y)) :
    (HaarGenE.haarGen G h hh n).Cert (PeakProd.cm ratR ratO (HaarGenE.haarGen G h hh n) ((HaarGenE.haarGen G h hh n).mul x y)) :=
  (HaarGenE.haarGen G h hh n).cert_ext _ _ (fun c => by
    have a1 := (HaarGenE.haarGen G h hh n).ev_add (PeakProd.cm ratR ratO (HaarGenE.haarGen G h hh n) x) ((HaarGenE.haarGen G h hh n).mul x (PeakProd.cm ratR ratO (HaarGenE.haarGen G h hh n) y)) c
    have a2 := (HaarGenE.haarGen G h hh n).ev_mul x (PeakProd.cm ratR ratO (HaarGenE.haarGen G h hh n) y) c
    have a3 := PeakProd.ev_cm ratR ratO (HaarGenE.haarGen G h hh n) x c
    have a4 := PeakProd.ev_cm ratR ratO (HaarGenE.haarGen G h hh n) y c
    have a5 := PeakProd.ev_cm ratR ratO (HaarGenE.haarGen G h hh n) ((HaarGenE.haarGen G h hh n).mul x y) c
    have a6 := (HaarGenE.haarGen G h hh n).ev_mul x y c
    rw [a1, a2, a3, a4, a5, a6]
    generalize (HaarGenE.haarGen G h hh n).ev x c = a
    generalize (HaarGenE.haarGen G h hh n).ev y c = b
    lib_ring) ((HaarGenE.haarGen G h hh n).cert_add _ _ h1 ((HaarGenE.haarGen G h hh n).cert_mul _ _ hx h2))

theorem cert_pw (hN : 0 < G.N) (b : Nat) (hb : b < n) : ∀ k, (HaarGenE.haarGen G h hh n).Cert (qL G h hh n k b) ∧
    (HaarGenE.haarGen G h hh n).Cert (PeakProd.cm ratR ratO (HaarGenE.haarGen G h hh n) (qL G h hh n k b))
  | 0 => ⟨(HaarGenE.haarGen G h hh n).cert_const _ one_nn, (HaarGenE.haarGen G h hh n).cert_ext ((HaarGenE.haarGen G h hh n).const ratR.zero) _ (fun c => by
      have a1 := (HaarGenE.haarGen G h hh n).ev_const ratR.zero c
      have a2 := PeakProd.ev_cm ratR ratO (HaarGenE.haarGen G h hh n) (qL G h hh n 0 b) c
      have a3 : (HaarGenE.haarGen G h hh n).ev (qL G h hh n 0 b) c = ratR.one := (HaarGenE.haarGen G h hh n).ev_const ratR.one c
      rw [a1, a2, a3]
      lib_ring) ((HaarGenE.haarGen G h hh n).cert_const _ (ratO.le_refl _))⟩
  | k + 1 =>
    have p := cert_pw hN b hb k
    have w := cert_wL G h hh n hN b hb
    ⟨(HaarGenE.haarGen G h hh n).cert_mul _ _ p.1 w.1, cert_mul1 G h hh n _ _ p.1 p.2 w.2⟩

/-- **1 − (w^k)² is certified** -/
theorem cert_q2 (hN : 0 < G.N) (k b : Nat) (hb : b < n) : (HaarGenE.haarGen G h hh n).Cert (PeakProd.cm ratR ratO (HaarGenE.haarGen G h hh n)
    ((HaarGenE.haarGen G h hh n).mul (qL G h hh n k b) (qL G h hh n k b))) :=
  have p := cert_pw G h hh n hN b hb k
  cert_mul1 G h hh n _ _ p.1 p.2 p.2

theorem pw_dbl (x : Q) : ∀ k, pwR ratR x (2 * k) = ratR.mul (pwR ratR x k) (pwR ratR x k)
  | 0 => by show ratR.one = ratR.mul ratR.one ratR.one; lib_ring
  | k + 1 => by
    show ratR.mul (ratR.mul (pwR ratR x (2 * k)) x) x = ratR.mul (ratR.mul (pwR ratR x k) x) (ratR.mul (pwR ratR x k) x)
    rw [pw_dbl x k]
    lib_ring

/-- **the box integrals of the peaked factors are integrals over the group** -/
theorem int_q (k b : Nat) (hb : b < n) :
    (HaarGenE.haarGen G h hh n).I ((HaarGenE.haarGen G h hh n).mul (qL G h hh n k b) (qL G h hh n k b)) = h (w0p G.N (2 * k)) ∧
    (HaarGenE.haarGen G h hh n).I ((HaarGenE.haarGen G h hh n).mul ((HaarGenE.haarGen G h hh n).mul (qL G h hh n k b) (qL G h hh n k b))
      (PeakProd.cm ratR ratO (HaarGenE.haarGen G h hh n) (wL G.N b))) = h (mpSub (w0p G.N (2 * k)) (w0p G.N (2 * k + 1))) := by
  have e1 : ∀ c, (HaarGenE.haarGen G h hh n).ev ((HaarGenE.haarGen G h hh n).mul (qL G h hh n k b) (qL G h hh n k b)) c
      = pwR ratR (evP (OneLink.atLink c b) (w0 G.N)) (2 * k) := fun c => by
    refine ((HaarGenE.haarGen G h hh n).ev_mul (qL G h hh n k b) (qL G h hh n k b) c).trans ?_
    rw [pw_dbl, ← ev_qL G h hh n k b c]
    rfl
  constructor
  · refine OneLink.int_link G h hh n b _ _ hb (only_of_vl _ _ (vl_w0p _ _)) (fun c => ?_)
    rw [ev_w0p]
    exact e1 c
  · refine OneLink.int_link G h hh n b _ _ hb (only_of_vl _ _ (vl_sub (vl_w0p _ _) (vl_w0p _ _))) (fun c => ?_)
    have e2 : (HaarGenE.haarGen G h hh n).ev (wL G.N b) c = evP (OneLink.atLink c b) (w0 G.N) := OneLink.ev_up G.N b (w0 G.N) (only_of_vl _ _ (only_vl G.N)) c
    rw [eB, ev_w0p, ev_w0p]
    show (HaarGenE.haarGen G h hh n).ev _ c = ratR.add (pwR ratR (evP (OneLink.atLink c b) (w0 G.N)) (2 * k))
      (ratR.neg (ratR.mul (pwR ratR (evP (OneLink.atLink c b) (w0 G.N)) (2 * k)) (evP (OneLink.atLink c b) (w0 G.N))))
    have a1 := (HaarGenE.haarGen G h hh n).ev_mul ((HaarGenE.haarGen G h hh n).mul (qL G h hh n k b) (qL G h hh n k b)) (PeakProd.cm ratR ratO (HaarGenE.haarGen G h hh n) (wL G.N b)) c
    have a2 := PeakProd.ev_cm ratR ratO (HaarGenE.haarGen G h hh n) (wL G.N b) c
    refine a1.trans ?_
    rw [e1, a2, e2]
    generalize pwR ratR (evP (OneLink.atLink c b) (w0 G.N)) (2 * k) = a
    generalize evP (OneLink.atLink c b) (w0 G.N) = x
    lib_ring

/-- 1 − w_p ≤ 8 Σ (1 − w_l), the code -/
def tri8 (N a b c d : Nat) : MP :=
  mpAdd (mpC (four (four (ratR.add ratR.one ratR.one)))) (mpAdd (mpNeg (mpMul (mpC (four (ratR.add ratR.one ratR.one)))
    (mpAdd (mpAdd (wL N a) (wL N b)) (mpAdd (wL N c) (wL N d))))) (mpAdd (wM N a b c d) (mpNeg (mpC ratR.one))))

/-- **8 Σ_{l ∈ p} (1 − w_l) − (1 − w_p) is certified** -/
theorem tri_w (hN : 0 < G.N) (a b c d : Nat) (ha : a < n) (hb : b < n) (hc : c < n) (hd : d < n) :
    (HaarGenE.haarGen G h hh n).Cert (tri8 G.N a b c d) := by
  have hk := ki_mul G.N hN
  have h2 := two_nQ_ne G.N hN
  have kk : invQ (ratR.add (nQ G.N) (nQ G.N)) = ratR.add (ki G.N) (ki G.N) := by
    have i := mul_invQ _ h2
    have i' : ratR.mul (ratR.add (nQ G.N) (nQ G.N)) (invQ (ratR.add (nQ G.N) (nQ G.N))) = ratR.one := i
    unfold four at hk
    generalize invQ (ratR.add (nQ G.N) (nQ G.N)) = u at i' ⊢
    generalize ki G.N = k at hk ⊢
    generalize nQ G.N = m at hk i'
    refine Eq.trans (b := ratR.mul (ratR.mul k (ratR.add (ratR.add m m) (ratR.add m m))) u) ?_ ?_
    · rw [hk]; lib_ring
    · refine Eq.trans (b := ratR.mul (ratR.add k k) (ratR.mul (ratR.add m m) u)) (by lib_ring) ?_
      rw [i']; lib_ring
  refine (HaarGenE.haarGen G h hh n).cert_ext (mpMul (mpC (invQ (ratR.add (nQ G.N) (nQ G.N)))) (triM G.N a b c d)) _ (fun y => ?_)
    ((HaarGenE.haarGen G h hh n).cert_mul _ _ ((HaarGenE.haarGen G h hh n).cert_const _ (inv_nn _ (add_nn (nQ_nn G.N) (nQ_nn G.N)) h2))
      (link_tri G h hh n a b c d ha hb hc hd))
  show evP (HaarGenI.valOf (2 * G.N * G.N) y) _ = evP (HaarGenI.valOf (2 * G.N * G.N) y) _
  generalize HaarGenI.valOf (2 * G.N * G.N) y = ρ
  unfold triM tri8 wM gapM
  repeat (first | rw [ev_fourC] | rw [ev_tM] | rw [ev_wL] | rw [eB] | rw [eA] | rw [eN] | rw [eM] | rw [evP_C])
  rw [kk]
  unfold four at hk
  unfold tV four
  generalize evP ρ (rtrM G.N (plaqM G.N a b c d)) = p
  generalize rtr G.N (Lv ρ G.N a) = ta
  generalize rtr G.N (Lv ρ G.N b) = tb
  generalize rtr G.N (Lv ρ G.N c) = tc
  generalize rtr G.N (Lv ρ G.N d) = td
  generalize ki G.N = k at hk ⊢
  generalize nQ G.N = m at hk ⊢
  have key : ∀ x y z : Q, x = ratR.add y (ratR.mul z (ratR.add (ratR.mul k (ratR.add (ratR.add m m) (ratR.add m m))) (ratR.neg ratR.one))) → x = y := by
    intro x y z e
    rw [e, hk]
    lib_ring
  refine key _ _ (ratR.add (four (four (ratR.add ratR.one ratR.one))) (ratR.neg ratR.one)) ?_
  unfold four
  lib_ring

end

end LinkW

#print axioms LinkW.fro_p1
#print axioms LinkW.ev_wL
#print axioms LinkW.cert_wL
#print axioms LinkW.at_wL
#print axioms LinkW.cert_pw
#print axioms LinkW.cert_q2
#print axioms LinkW.int_q
#print axioms LinkW.tri_w
