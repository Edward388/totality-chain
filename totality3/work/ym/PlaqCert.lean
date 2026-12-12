/-
  ym/PlaqCert — T45C-g1 step 29 (plaquette weights, part 4): for every gauge group G and every plaquette with links
  a, b, c, d of the box, 2N − 2 Re tr(U_a U_b U_c* U_d*) is certified in the polynomial model: it is the sum of the
  squares of the entries of U_a U_b − U_d U_c plus an element of the ideal of the unitarity equations of the links.
    linkV, plaqM, rtrM, gapM   the link matrices, the plaquette matrix, Re tr, and 2N − 2 Re tr P as polynomials
    sosD, Jm                   the squares and the ideal element
    gap_split                  value(gapM) = value(Σ squares) + value(Jm) at every point
    ideal_Jm                   Jm lies in the ideal of the equations of G on the links (a, b, c, d < n)
    cert_gap                   the certificate (HaarGenE.CertP)
  Lean 4 core only, no axioms.
-/
import ym.HaarGenE
import ym.PlaqUnit

namespace PlaqCert

open LibRat Open.YangMills Open.YangMillsC Open.YangMillsC.Lem PlaqAlg PlaqUnit Open.YangMillsC.RatORing

/-- the matrix of link b of the box -/
def linkV (N b : Nat) : CM := cmVar N (b * (2 * N * N))

/-- the plaquette matrix U_a U_b U_c* U_d* -/
def plaqM (N a b c d : Nat) : CM :=
  cmMul N (cmMul N (cmMul N (linkV N a) (linkV N b)) (cmStar (linkV N c))) (cmStar (linkV N d))

/-- Re tr A as a polynomial -/
def rtrM (N : Nat) (A : CM) : MP := sumR (fun i => (A i i).1) N

/-- 2N − 2 Re tr P -/
def gapM (N a b c d : Nat) : MP :=
  mpSub (mpC (ratR.add (nQ N) (nQ N))) (mpAdd (rtrM N (plaqM N a b c d)) (rtrM N (plaqM N a b c d)))

/-- the value of link b -/
def Lv (ρ : Nat → Q) (N b : Nat) : CQ := evCM ρ (linkV N b)

/-! ## values -/

theorem ev_mul2 (ρ : Nat → Q) (N : Nat) (A B : CM) (X Y : CQ) (hA : ∀ i j, evCM ρ A i j = X i j)
    (hB : ∀ i j, evCM ρ B i j = Y i j) (i j : Nat) : evCM ρ (cmMul N A B) i j = qMul N X Y i j :=
  (ev_cmMul ρ N A B i j).trans (qMul_congr N _ _ _ _ hA hB i j)

theorem ev_star2 (ρ : Nat → Q) (A : CM) (X : CQ) (hA : ∀ i j, evCM ρ A i j = X i j) (i j : Nat) :
    evCM ρ (cmStar A) i j = qStar X i j :=
  (ev_cmStar ρ A i j).trans (qStar_congr _ _ hA i j)

theorem ev_plaq (ρ : Nat → Q) (N a b c d i j : Nat) :
    evCM ρ (plaqM N a b c d) i j =
      qMul N (qMul N (qMul N (Lv ρ N a) (Lv ρ N b)) (qStar (Lv ρ N c))) (qStar (Lv ρ N d)) i j :=
  ev_mul2 ρ N _ _ _ _
    (ev_mul2 ρ N _ _ _ _ (ev_mul2 ρ N _ _ _ _ (fun _ _ => rfl) (fun _ _ => rfl)) (ev_star2 ρ _ _ (fun _ _ => rfl)))
    (ev_star2 ρ _ _ (fun _ _ => rfl)) i j

theorem ev_rtr_plaq (ρ : Nat → Q) (N a b c d : Nat) :
    evP ρ (rtrM N (plaqM N a b c d)) =
      rtr N (qMul N (qMul N (qMul N (Lv ρ N a) (Lv ρ N b)) (qStar (Lv ρ N c))) (qStar (Lv ρ N d))) :=
  (evP_sumR ρ _ N).trans (sQ_ext N _ _ (fun i => congrArg Prod.fst (ev_plaq ρ N a b c d i i)))

theorem ev_gapM (ρ : Nat → Q) (N a b c d : Nat) :
    evP ρ (gapM N a b c d) = ratR.add (ratR.add (nQ N) (nQ N))
      (ratR.neg (ratR.add (rtr N (qMul N (qMul N (qMul N (Lv ρ N a) (Lv ρ N b)) (qStar (Lv ρ N c))) (qStar (Lv ρ N d))))
        (rtr N (qMul N (qMul N (qMul N (Lv ρ N a) (Lv ρ N b)) (qStar (Lv ρ N c))) (qStar (Lv ρ N d)))))) := by
  show evP ρ (mpSub _ _) = _
  rw [evP_sub, evP_C, evP_add, ev_rtr_plaq]
  rfl

/-! ## the squares -/

/-- the concatenation f 0 ++ … ++ f (n−1) -/
def dL {α : Type} : Nat → (Nat → List α) → List α
  | 0, _ => []
  | n + 1, f => dL n f ++ f n

theorem evP_sosL_app (ρ : Nat → Q) : ∀ D1 D2 : List (Q × MP),
    evP ρ (HaarGenE.sosL (D1 ++ D2)) = ratR.add (evP ρ (HaarGenE.sosL D1)) (evP ρ (HaarGenE.sosL D2))
  | [], D2 => by
    show evP ρ (HaarGenE.sosL D2) = ratR.add ratR.zero (evP ρ (HaarGenE.sosL D2))
    generalize evP ρ (HaarGenE.sosL D2) = x
    q_ring
  | e :: D1, D2 => by
    show evP ρ (mpAdd (mpScale e.1 [] (mpMul e.2 e.2)) (HaarGenE.sosL (D1 ++ D2))) =
      ratR.add (evP ρ (mpAdd (mpScale e.1 [] (mpMul e.2 e.2)) (HaarGenE.sosL D1))) (evP ρ (HaarGenE.sosL D2))
    rw [evP_add, evP_add, evP_sosL_app ρ D1 D2]
    generalize evP ρ (mpScale e.1 [] (mpMul e.2 e.2)) = x
    generalize evP ρ (HaarGenE.sosL D1) = y; generalize evP ρ (HaarGenE.sosL D2) = z
    q_ring

theorem evP_sosL_dL (ρ : Nat → Q) (f : Nat → List (Q × MP)) : ∀ n : Nat,
    evP ρ (HaarGenE.sosL (dL n f)) = sQ n (fun k => evP ρ (HaarGenE.sosL (f k)))
  | 0 => rfl
  | n + 1 => by
    show evP ρ (HaarGenE.sosL (dL n f ++ f n)) = _
    rw [evP_sosL_app, evP_sosL_dL ρ f n, sQ_succ]

/-- Re (U_a U_b − U_d U_c)_ij -/
def dRe (N a b c d i j : Nat) : MP :=
  mpSub (cmMul N (linkV N a) (linkV N b) i j).1 (cmMul N (linkV N d) (linkV N c) i j).1

/-- Im (U_a U_b − U_d U_c)_ij -/
def dIm (N a b c d i j : Nat) : MP :=
  mpSub (cmMul N (linkV N a) (linkV N b) i j).2 (cmMul N (linkV N d) (linkV N c) i j).2

def sosD (N a b c d : Nat) : List (Q × MP) :=
  dL N (fun i => dL N (fun j => [(ratR.one, dRe N a b c d i j), (ratR.one, dIm N a b c d i j)]))

theorem ev_sosD (ρ : Nat → Q) (N a b c d : Nat) :
    evP ρ (HaarGenE.sosL (sosD N a b c d)) =
      fro N (qSub (qMul N (Lv ρ N a) (Lv ρ N b)) (qMul N (Lv ρ N d) (Lv ρ N c))) := by
  unfold sosD
  rw [evP_sosL_dL]
  refine sQ_ext N _ _ (fun i => ?_)
  try dsimp only
  rw [evP_sosL_dL]
  refine sQ_ext N _ _ (fun j => ?_)
  try dsimp only
  have e1 := ev_mul2 ρ N (linkV N a) (linkV N b) (Lv ρ N a) (Lv ρ N b) (fun _ _ => rfl) (fun _ _ => rfl) i j
  have e2 := ev_mul2 ρ N (linkV N d) (linkV N c) (Lv ρ N d) (Lv ρ N c) (fun _ _ => rfl) (fun _ _ => rfl) i j
  have r1 : evP ρ (dRe N a b c d i j) =
      ratR.add (qMul N (Lv ρ N a) (Lv ρ N b) i j).1 (ratR.neg (qMul N (Lv ρ N d) (Lv ρ N c) i j).1) := by
    show evP ρ (mpSub _ _) = _
    rw [evP_sub]
    have rr := congr (congrArg qsub (congrArg Prod.fst e1)) (congrArg Prod.fst e2)
    exact rr
  have r2 : evP ρ (dIm N a b c d i j) =
      ratR.add (qMul N (Lv ρ N a) (Lv ρ N b) i j).2 (ratR.neg (qMul N (Lv ρ N d) (Lv ρ N c) i j).2) := by
    show evP ρ (mpSub _ _) = _
    rw [evP_sub]
    have rr := congr (congrArg qsub (congrArg Prod.snd e1)) (congrArg Prod.snd e2)
    exact rr
  show evP ρ (mpAdd (mpScale ratR.one [] (mpMul (dRe N a b c d i j) (dRe N a b c d i j)))
      (mpAdd (mpScale ratR.one [] (mpMul (dIm N a b c d i j) (dIm N a b c d i j))) [])) =
    ratR.add (ratR.mul (ratR.add (qMul N (Lv ρ N a) (Lv ρ N b) i j).1 (ratR.neg (qMul N (Lv ρ N d) (Lv ρ N c) i j).1))
        (ratR.add (qMul N (Lv ρ N a) (Lv ρ N b) i j).1 (ratR.neg (qMul N (Lv ρ N d) (Lv ρ N c) i j).1)))
      (ratR.mul (ratR.add (qMul N (Lv ρ N a) (Lv ρ N b) i j).2 (ratR.neg (qMul N (Lv ρ N d) (Lv ρ N c) i j).2))
        (ratR.add (qMul N (Lv ρ N a) (Lv ρ N b) i j).2 (ratR.neg (qMul N (Lv ρ N d) (Lv ρ N c) i j).2)))
  rw [evP_add, evP_add, evP_scale, evP_scale, evP_mul, evP_mul, r1, r2]
  generalize ratR.add (qMul N (Lv ρ N a) (Lv ρ N b) i j).1 (ratR.neg (qMul N (Lv ρ N d) (Lv ρ N c) i j).1) = x
  generalize ratR.add (qMul N (Lv ρ N a) (Lv ρ N b) i j).2 (ratR.neg (qMul N (Lv ρ N d) (Lv ρ N c) i j).2) = y
  show ratR.add (ratR.mul (ratR.mul ratR.one ratR.one) (ratR.mul x x))
    (ratR.add (ratR.mul (ratR.mul ratR.one ratR.one) (ratR.mul y y)) ratR.zero) = _
  lib_ring

/-! ## the ideal element -/

/-- U_b U_b* -/
def MM (N b : Nat) : CM := cmMul N (linkV N b) (cmStar (linkV N b))

/-- (Re(U_a*U_a − I)_kl) Re(U_b U_b*)_lk − Im(U_a*U_a)_kl Im(U_b U_b*)_lk -/
def eTM (N a b k l : Nat) : MP :=
  mpSub (mpMul (HaarGenJ.shiftUp (a * (2 * N * N)) (uRe N k l)) (MM N b l k).1)
    (mpMul (HaarGenJ.shiftUp (a * (2 * N * N)) (uIm N k l)) (MM N b l k).2)

/-- ‖U_a U_b‖² − N as a combination of unitarity defects -/
def defM (N a b : Nat) : MP :=
  mpAdd (sumR (fun k => sumR (fun l => eTM N a b k l) N) N)
    (sumR (fun k => HaarGenJ.shiftUp (b * (2 * N * N)) (uRe N k k)) N)

def Jm (N a b c d : Nat) : MP := mpAdd (mpNeg (defM N a b)) (mpNeg (defM N d c))

theorem ev_MM (ρ : Nat → Q) (N b l k : Nat) :
    evCM ρ (MM N b) l k = qMul N (Lv ρ N b) (qStar (Lv ρ N b)) l k :=
  ev_mul2 ρ N _ _ _ _ (fun _ _ => rfl) (ev_star2 ρ _ _ (fun _ _ => rfl)) l k

theorem ev_eTM (ρ : Nat → Q) (N a b k l : Nat) :
    evP ρ (eTM N a b k l) = eT (qMul N (qStar (Lv ρ N a)) (Lv ρ N a)) (qMul N (Lv ρ N b) (qStar (Lv ρ N b))) k l := by
  show evP ρ (mpSub _ _) = _
  rw [evP_sub, evP_mul, evP_mul, HaarGenJ.evP_up, HaarGenJ.evP_up, ev_uRe, ev_uIm]
  have e1 : evP ρ (MM N b l k).1 = (qMul N (Lv ρ N b) (qStar (Lv ρ N b)) l k).1 := congrArg Prod.fst (ev_MM ρ N b l k)
  have e2 : evP ρ (MM N b l k).2 = (qMul N (Lv ρ N b) (qStar (Lv ρ N b)) l k).2 := congrArg Prod.snd (ev_MM ρ N b l k)
  rw [e1, e2]
  rfl

theorem ev_dg (ρ : Nat → Q) (N b k : Nat) :
    evP ρ (HaarGenJ.shiftUp (b * (2 * N * N)) (uRe N k k)) = dgB N (Lv ρ N b) k := by
  rw [HaarGenJ.evP_up, ev_uRe, dl_self]
  rfl

theorem ev_defM (ρ : Nat → Q) (N a b : Nat) : evP ρ (defM N a b) = defP N (Lv ρ N a) (Lv ρ N b) := by
  show evP ρ (mpAdd _ _) = _
  rw [evP_add, evP_sumR, evP_sumR]
  exact congr (congrArg ratR.add
    (sQ_ext N _ _ (fun k => (evP_sumR ρ _ N).trans (sQ_ext N _ _ (fun l => ev_eTM ρ N a b k l)))))
    (sQ_ext N _ _ (fun k => ev_dg ρ N b k))

theorem ev_Jm (ρ : Nat → Q) (N a b c d : Nat) :
    evP ρ (Jm N a b c d) =
      ratR.add (ratR.neg (defP N (Lv ρ N a) (Lv ρ N b))) (ratR.neg (defP N (Lv ρ N d) (Lv ρ N c))) := by
  show evP ρ (mpAdd _ _) = _
  rw [evP_add, evP_neg, evP_neg, ev_defM, ev_defM]
  rfl

/-- **2N − 2 Re tr P = Σ squares + Jm at every point** -/
theorem gap_split (ρ : Nat → Q) (N a b c d : Nat) :
    evP ρ (gapM N a b c d) = ratR.add (evP ρ (HaarGenE.sosL (sosD N a b c d))) (evP ρ (Jm N a b c d)) := by
  rw [ev_gapM, ev_sosD, ev_Jm,
    plaq_gap N (Lv ρ N a) (Lv ρ N b) (Lv ρ N c) (Lv ρ N d)]
  generalize rtr N (qMul N (qMul N (qMul N (Lv ρ N a) (Lv ρ N b)) (qStar (Lv ρ N c))) (qStar (Lv ρ N d))) = t
  generalize fro N (qSub (qMul N (Lv ρ N a) (Lv ρ N b)) (qMul N (Lv ρ N d) (Lv ρ N c))) = f
  generalize defP N (Lv ρ N a) (Lv ρ N b) = x; generalize defP N (Lv ρ N d) (Lv ρ N c) = y
  lib_ring

/-! ## the other sign: 2N + 2 Re tr P -/

/-- − Y -/
def qNeg (Y : CQ) : CQ := fun i j => (ratR.neg (Y i j).1, ratR.neg (Y i j).2)

theorem fro_neg (N : Nat) (Y : CQ) : fro N (qNeg Y) = fro N Y :=
  sQ_ext N _ _ (fun i => sQ_ext N _ _ (fun j => by
    show ratR.add (ratR.mul (ratR.neg (Y i j).1) (ratR.neg (Y i j).1)) (ratR.mul (ratR.neg (Y i j).2) (ratR.neg (Y i j).2)) =
      ratR.add (ratR.mul (Y i j).1 (Y i j).1) (ratR.mul (Y i j).2 (Y i j).2)
    generalize (Y i j).1 = a; generalize (Y i j).2 = b
    lib_ring))

theorem rtr_neg (N : Nat) (X Y : CQ) : rtr N (qMul N X (qStar (qNeg Y))) = ratR.neg (rtr N (qMul N X (qStar Y))) := by
  rw [rtr_XYs, rtr_XYs]
  rw [sQ_ext N _ (fun i => ratR.neg (sQ N (fun j => pXY X Y i j))) (fun i => by
    rw [← sQ_neg]
    exact sQ_ext N _ _ (fun j => by
      show ratR.add (ratR.mul (X i j).1 (ratR.neg (Y i j).1)) (ratR.mul (X i j).2 (ratR.neg (Y i j).2)) =
        ratR.neg (ratR.add (ratR.mul (X i j).1 (Y i j).1) (ratR.mul (X i j).2 (Y i j).2))
      generalize (X i j).1 = a; generalize (X i j).2 = b; generalize (Y i j).1 = c; generalize (Y i j).2 = d
      lib_ring)), sQ_neg]

/-- **2N + 2 Re tr(A B C* D*) = ‖AB + DC‖² − defP A B − defP D C** -/
theorem plaq_gapP (N : Nat) (A B C D : CQ) :
    ratR.add (ratR.add (nQ N) (nQ N))
      (ratR.add (rtr N (qMul N (qMul N (qMul N A B) (qStar C)) (qStar D)))
        (rtr N (qMul N (qMul N (qMul N A B) (qStar C)) (qStar D)))) =
      ratR.add (fro N (qSub (qMul N A B) (qNeg (qMul N D C)))) (ratR.neg (ratR.add (defP N A B) (defP N D C))) := by
  have h := trace_gap N (qMul N A B) (qNeg (qMul N D C)) (nQ N)
  rw [rtr_neg, fro_neg, fro_AB, fro_AB] at h
  rw [tr_plaq, h]
  generalize rtr N (qMul N (qMul N A B) (qStar (qMul N D C))) = t
  generalize fro N (qSub (qMul N A B) (qNeg (qMul N D C))) = f
  generalize defP N A B = x; generalize defP N D C = y; generalize nQ N = n
  lib_ring

/-- 2N + 2 Re tr P -/
def gapPM (N a b c d : Nat) : MP :=
  mpAdd (mpC (ratR.add (nQ N) (nQ N))) (mpAdd (rtrM N (plaqM N a b c d)) (rtrM N (plaqM N a b c d)))

theorem ev_gapPM (ρ : Nat → Q) (N a b c d : Nat) :
    evP ρ (gapPM N a b c d) = ratR.add (ratR.add (nQ N) (nQ N))
      (ratR.add (rtr N (qMul N (qMul N (qMul N (Lv ρ N a) (Lv ρ N b)) (qStar (Lv ρ N c))) (qStar (Lv ρ N d))))
        (rtr N (qMul N (qMul N (qMul N (Lv ρ N a) (Lv ρ N b)) (qStar (Lv ρ N c))) (qStar (Lv ρ N d))))) := by
  show evP ρ (mpAdd _ _) = _
  rw [evP_add, evP_C, evP_add, ev_rtr_plaq]
  rfl

/-- Re (U_a U_b + U_d U_c)_ij -/
def pRe (N a b c d i j : Nat) : MP :=
  mpAdd (cmMul N (linkV N a) (linkV N b) i j).1 (cmMul N (linkV N d) (linkV N c) i j).1

/-- Im (U_a U_b + U_d U_c)_ij -/
def pIm (N a b c d i j : Nat) : MP :=
  mpAdd (cmMul N (linkV N a) (linkV N b) i j).2 (cmMul N (linkV N d) (linkV N c) i j).2

def sosDP (N a b c d : Nat) : List (Q × MP) :=
  dL N (fun i => dL N (fun j => [(ratR.one, pRe N a b c d i j), (ratR.one, pIm N a b c d i j)]))

theorem ev_sosDP (ρ : Nat → Q) (N a b c d : Nat) :
    evP ρ (HaarGenE.sosL (sosDP N a b c d)) =
      fro N (qSub (qMul N (Lv ρ N a) (Lv ρ N b)) (qNeg (qMul N (Lv ρ N d) (Lv ρ N c)))) := by
  unfold sosDP
  rw [evP_sosL_dL]
  refine sQ_ext N _ _ (fun i => ?_)
  try dsimp only
  rw [evP_sosL_dL]
  refine sQ_ext N _ _ (fun j => ?_)
  try dsimp only
  have e1 := ev_mul2 ρ N (linkV N a) (linkV N b) (Lv ρ N a) (Lv ρ N b) (fun _ _ => rfl) (fun _ _ => rfl) i j
  have e2 := ev_mul2 ρ N (linkV N d) (linkV N c) (Lv ρ N d) (Lv ρ N c) (fun _ _ => rfl) (fun _ _ => rfl) i j
  have r1 : evP ρ (pRe N a b c d i j) =
      ratR.add (qMul N (Lv ρ N a) (Lv ρ N b) i j).1 (qMul N (Lv ρ N d) (Lv ρ N c) i j).1 := by
    show evP ρ (mpAdd _ _) = _
    rw [evP_add]
    have rr := congr (congrArg addQ (congrArg Prod.fst e1)) (congrArg Prod.fst e2)
    exact rr
  have r2 : evP ρ (pIm N a b c d i j) =
      ratR.add (qMul N (Lv ρ N a) (Lv ρ N b) i j).2 (qMul N (Lv ρ N d) (Lv ρ N c) i j).2 := by
    show evP ρ (mpAdd _ _) = _
    rw [evP_add]
    have rr := congr (congrArg addQ (congrArg Prod.snd e1)) (congrArg Prod.snd e2)
    exact rr
  show evP ρ (mpAdd (mpScale ratR.one [] (mpMul (pRe N a b c d i j) (pRe N a b c d i j)))
      (mpAdd (mpScale ratR.one [] (mpMul (pIm N a b c d i j) (pIm N a b c d i j))) [])) =
    ratR.add (ratR.mul (ratR.add (qMul N (Lv ρ N a) (Lv ρ N b) i j).1 (ratR.neg (ratR.neg (qMul N (Lv ρ N d) (Lv ρ N c) i j).1)))
        (ratR.add (qMul N (Lv ρ N a) (Lv ρ N b) i j).1 (ratR.neg (ratR.neg (qMul N (Lv ρ N d) (Lv ρ N c) i j).1))))
      (ratR.mul (ratR.add (qMul N (Lv ρ N a) (Lv ρ N b) i j).2 (ratR.neg (ratR.neg (qMul N (Lv ρ N d) (Lv ρ N c) i j).2)))
        (ratR.add (qMul N (Lv ρ N a) (Lv ρ N b) i j).2 (ratR.neg (ratR.neg (qMul N (Lv ρ N d) (Lv ρ N c) i j).2))))
  rw [evP_add, evP_add, evP_scale, evP_scale, evP_mul, evP_mul, r1, r2]
  generalize (qMul N (Lv ρ N a) (Lv ρ N b) i j).1 = x1; generalize (qMul N (Lv ρ N d) (Lv ρ N c) i j).1 = y1
  generalize (qMul N (Lv ρ N a) (Lv ρ N b) i j).2 = x2; generalize (qMul N (Lv ρ N d) (Lv ρ N c) i j).2 = y2
  show ratR.add (ratR.mul (ratR.mul ratR.one ratR.one) (ratR.mul (ratR.add x1 y1) (ratR.add x1 y1)))
    (ratR.add (ratR.mul (ratR.mul ratR.one ratR.one) (ratR.mul (ratR.add x2 y2) (ratR.add x2 y2))) ratR.zero) = _
  lib_ring

/-- **2N + 2 Re tr P = Σ squares + Jm at every point** -/
theorem gap_splitP (ρ : Nat → Q) (N a b c d : Nat) :
    evP ρ (gapPM N a b c d) = ratR.add (evP ρ (HaarGenE.sosL (sosDP N a b c d))) (evP ρ (Jm N a b c d)) := by
  rw [ev_gapPM, ev_sosDP, ev_Jm, plaq_gapP N (Lv ρ N a) (Lv ρ N b) (Lv ρ N c) (Lv ρ N d)]
  generalize fro N (qSub (qMul N (Lv ρ N a) (Lv ρ N b)) (qNeg (qMul N (Lv ρ N d) (Lv ρ N c)))) = f
  generalize defP N (Lv ρ N a) (Lv ρ N b) = x; generalize defP N (Lv ρ N d) (Lv ρ N c) = y
  lib_ring

/-! ## the certificate -/

section
variable (G : GG)

theorem ideal_base (n b : Nat) (u : MP) (hu : u ∈ G.all) (ho : OnlyX G.N u) (hb : b < n) :
    HaarGenJ.IdealE G n (HaarGenJ.shiftB G b u) :=
  ⟨[(b, u, mpC oneQ)], (fun g hg => by
    cases hg with
    | head => exact ⟨hb, hu, ho⟩
    | tail _ h => nomatch h),
   fun c => by
    show evP (HaarGenI.valOf (2 * G.N * G.N) c) (HaarGenJ.shiftB G b u) =
      evP (HaarGenI.valOf (2 * G.N * G.N) c) (mpAdd (mpMul (HaarGenJ.shiftB G b u) (mpC oneQ)) [])
    rw [evP_add, evP_mul, evP_C]
    generalize evP (HaarGenI.valOf (2 * G.N * G.N) c) (HaarGenJ.shiftB G b u) = x
    show x = ratR.add (ratR.mul x ratR.one) ratR.zero
    lib_ring⟩

theorem ideal_neg (n : Nat) (J : MP) (hJ : HaarGenJ.IdealE G n J) : HaarGenJ.IdealE G n (mpNeg J) :=
  HaarGenE.ideal_ext G n (mpMul J (mpC (negQ oneQ))) (mpNeg J) (fun c => by
    show evP (HaarGenI.valOf (2 * G.N * G.N) c) (mpMul J (mpC (negQ oneQ))) = evP (HaarGenI.valOf (2 * G.N * G.N) c) (mpNeg J)
    rw [evP_mul, evP_C, evP_neg]
    generalize evP (HaarGenI.valOf (2 * G.N * G.N) c) J = x
    show ratR.mul x (ratR.neg ratR.one) = ratR.neg x
    lib_ring) (HaarGenE.ideal_mul G n J _ hJ)

theorem ideal_sub (n : Nat) (J1 J2 : MP) (h1 : HaarGenJ.IdealE G n J1) (h2 : HaarGenJ.IdealE G n J2) :
    HaarGenJ.IdealE G n (mpSub J1 J2) :=
  HaarGenE.ideal_app G n _ _ h1 (ideal_neg G n J2 h2)

theorem ideal_sumR (n : Nat) (f : Nat → MP) : ∀ m : Nat, (∀ k, k < m → HaarGenJ.IdealE G n (f k)) →
    HaarGenJ.IdealE G n (sumR f m)
  | 0, _ => HaarGenE.ideal_nil G n
  | m + 1, h => HaarGenE.ideal_app G n _ _ (ideal_sumR n f m (fun k hk => h k (Nat.lt_succ_of_lt hk)))
      (h m (Nat.lt_succ_self m))

theorem ideal_defM (n a b : Nat) (ha : a < n) (hb : b < n) : HaarGenJ.IdealE G n (defM G.N a b) :=
  HaarGenE.ideal_app G n _ _
    (ideal_sumR G n _ G.N (fun k hk => ideal_sumR G n _ G.N (fun l hl =>
      ideal_sub G n _ _
        (HaarGenE.ideal_mul G n _ _ (ideal_base G n a _ (mem_uRe G k l hk hl) (only_uRe G.N k l hk hl) ha))
        (HaarGenE.ideal_mul G n _ _ (ideal_base G n a _ (mem_uIm G k l hk hl) (only_uIm G.N k l hk hl) ha)))))
    (ideal_sumR G n _ G.N (fun k hk => ideal_base G n b _ (mem_uRe G k k hk hk) (only_uRe G.N k k hk hk) hb))

theorem ideal_Jm (n a b c d : Nat) (ha : a < n) (hb : b < n) (hc : c < n) (hd : d < n) :
    HaarGenJ.IdealE G n (Jm G.N a b c d) :=
  HaarGenE.ideal_app G n _ _ (ideal_neg G n _ (ideal_defM G n a b ha hb)) (ideal_neg G n _ (ideal_defM G n d c hd hc))

theorem mem_dL {α : Type} (f : Nat → List α) (e : α) : ∀ n : Nat, e ∈ dL n f → ∃ k, e ∈ f k
  | 0, h => nomatch h
  | n + 1, h => by
    rcases MPIdent.mem_app_or h with h1 | h2
    · exact mem_dL f e n h1
    · exact ⟨n, h2⟩

theorem sosD_nn (N a b c d : Nat) : ∀ e, e ∈ sosD N a b c d → ratO.le ratR.zero e.1 := fun e he => by
  obtain ⟨i, hi⟩ := mem_dL _ e N he
  obtain ⟨j, hj⟩ := mem_dL _ e N hi
  cases hj with
  | head => exact RatORing.one_nn
  | tail _ h' =>
    cases h' with
    | head => exact RatORing.one_nn
    | tail _ h'' => nomatch h''

/-- **the plaquette certificate: 2N − 2 Re tr(U_a U_b U_c* U_d*) is a sum of squares modulo the equations of G** -/
theorem cert_gap {Gc : Type} (enc : List Gc → List (Nat → Q)) (n a b c d : Nat)
    (ha : a < n) (hb : b < n) (hc : c < n) (hd : d < n) :
    HaarGenE.CertP G enc n (gapM G.N a b c d) :=
  ⟨sosD G.N a b c d, Jm G.N a b c d, sosD_nn G.N a b c d, ideal_Jm G n a b c d ha hb hc hd,
    fun y => gap_split _ G.N a b c d⟩

theorem sosDP_nn (N a b c d : Nat) : ∀ e, e ∈ sosDP N a b c d → ratO.le ratR.zero e.1 := fun e he => by
  obtain ⟨i, hi⟩ := mem_dL _ e N he
  obtain ⟨j, hj⟩ := mem_dL _ e N hi
  cases hj with
  | head => exact RatORing.one_nn
  | tail _ h' =>
    cases h' with
    | head => exact RatORing.one_nn
    | tail _ h'' => nomatch h''

/-- **the other sign: 2N + 2 Re tr(U_a U_b U_c* U_d*) is a sum of squares modulo the equations of G** -/
theorem cert_gapP {Gc : Type} (enc : List Gc → List (Nat → Q)) (n a b c d : Nat)
    (ha : a < n) (hb : b < n) (hc : c < n) (hd : d < n) :
    HaarGenE.CertP G enc n (gapPM G.N a b c d) :=
  ⟨sosDP G.N a b c d, Jm G.N a b c d, sosDP_nn G.N a b c d, ideal_Jm G n a b c d ha hb hc hd,
    fun y => gap_splitP _ G.N a b c d⟩

end

end PlaqCert

#print axioms PlaqCert.ev_rtr_plaq
#print axioms PlaqCert.ev_sosD
#print axioms PlaqCert.ev_defM
#print axioms PlaqCert.gap_split
#print axioms PlaqCert.ideal_base
#print axioms PlaqCert.ideal_Jm
#print axioms PlaqCert.cert_gap
#print axioms PlaqCert.plaq_gapP
#print axioms PlaqCert.gap_splitP
#print axioms PlaqCert.cert_gapP
