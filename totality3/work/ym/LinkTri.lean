/-
  ym/LinkTri — T45C, UV2 step (b): the distance of a plaquette from the identity against the distances of its four links, for every
  gauge group G of N × N matrices, as a certificate (squares plus the equations of G).
  With P = A B C* D*, 2N − 2 Re tr P is ‖AB − DC‖² modulo the equations U*U = 1, and
      AB − DC = A(B − 1) + (A − 1) − D(C − 1) − (D − 1),     ‖X + Y − Z − W‖² ≤ 4 (‖X‖² + ‖Y‖² + ‖Z‖² + ‖W‖²).
    mul_m1       A(B − 1) = AB − A, entry by entry
    fro_m1       ‖A − 1‖² = 2N − 2 Re tr A + the unitarity defect of A
    sum4         the four-term identity summed over the entries
    tri_val      **4 Σ_l (2N − 2 Re tr U_l) − (2N − 2 Re tr P) = squares + defects, at every point**
    link_tri     **the certificate of 2N − 2 Re tr P ≤ 4 Σ_l (2N − 2 Re tr U_l)**
  Lean 4 core only, no axioms.
-/
import ym.PlaqCert

namespace LinkTri

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem PlaqAlg PlaqUnit PlaqCert Open.YangMillsC.RatORing

theorem beq_symm : ∀ a b : Nat, Nat.beq a b = Nat.beq b a
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | a + 1, b + 1 => beq_symm a b

theorem dl_symm (a b : Nat) : dl a b = dl b a := by
  unfold dl
  rw [beq_symm]

/-- A − 1 -/
def m1 (A : CQ) : CQ := fun i j => (ratR.add (A i j).1 (ratR.neg (dl i j)), (A i j).2)

theorem mul_m1 (N : Nat) (A B : CQ) (i j : Nat) (hj : j < N) :
    (qMul N A (m1 B) i j).1 = ratR.add (qMul N A B i j).1 (ratR.neg (A i j).1) ∧
    (qMul N A (m1 B) i j).2 = ratR.add (qMul N A B i j).2 (ratR.neg (A i j).2) := by
  constructor
  · show sQ N (fun k => ratR.add (ratR.mul (A i k).1 (ratR.add (B k j).1 (ratR.neg (dl k j)))) (ratR.neg (ratR.mul (A i k).2 (B k j).2))) = _
    refine (sQ_ext N _ (fun k => ratR.add (ratR.add (ratR.mul (A i k).1 (B k j).1) (ratR.neg (ratR.mul (A i k).2 (B k j).2)))
      (ratR.neg (ratR.mul (dl j k) (A i k).1))) (fun k => ?_)).trans ?_
    · rw [dl_symm k j]
      generalize dl j k = z
      lib_ring
    · rw [sQ_add, sQ_neg, sQ_delta (fun k => (A i k).1) N j hj]
      rfl
  · show sQ N (fun k => ratR.add (ratR.mul (A i k).1 (B k j).2) (ratR.mul (A i k).2 (ratR.add (B k j).1 (ratR.neg (dl k j))))) = _
    refine (sQ_ext N _ (fun k => ratR.add (ratR.add (ratR.mul (A i k).1 (B k j).2) (ratR.mul (A i k).2 (B k j).1))
      (ratR.neg (ratR.mul (dl j k) (A i k).2))) (fun k => ?_)).trans ?_
    · rw [dl_symm k j]
      generalize dl j k = z
      lib_ring
    · rw [sQ_add, sQ_neg, sQ_delta (fun k => (A i k).2) N j hj]
      rfl

/-- **‖A − 1‖² = 2N − 2 Re tr A + Σ (defects)** -/
theorem fro_m1 (N : Nat) (A : CQ) : fro N (m1 A) =
    ratR.add (ratR.add (ratR.add (nQ N) (nQ N)) (ratR.neg (ratR.add (rtr N A) (rtr N A)))) (sQ N (fun k => dgB N A k)) := by
  have e : fro N (m1 A) = ratR.add (fro N A) (sQ N (fun k => sQ N (fun l => ratR.mul (dl k l) (ratR.add (dl k l) (ratR.neg (ratR.add (A k l).1 (A k l).1)))))) := by
    show sQ N (fun i => sQ N (fun j => nsq (m1 A i j))) = ratR.add (sQ N (fun i => sQ N (fun j => nsq (A i j)))) _
    rw [← sQ_add2]
    refine sQ_ext N _ _ (fun i => sQ_ext N _ _ (fun j => ?_))
    show ratR.add (ratR.mul (ratR.add (A i j).1 (ratR.neg (dl i j))) (ratR.add (A i j).1 (ratR.neg (dl i j)))) (ratR.mul (A i j).2 (A i j).2)
      = ratR.add (ratR.add (ratR.mul (A i j).1 (A i j).1) (ratR.mul (A i j).2 (A i j).2)) _
    generalize dl i j = z
    generalize (A i j).1 = a
    generalize (A i j).2 = b
    lib_ring
  have d : sQ N (fun k => ratR.add (dl k k) (ratR.neg (ratR.add (A k k).1 (A k k).1))) = ratR.add (nQ N) (ratR.neg (ratR.add (rtr N A) (rtr N A))) := by
    rw [sQ_ext N _ (fun k => ratR.add ratR.one (ratR.neg (ratR.add (A k k).1 (A k k).1))) (fun k => by rw [dl_self]), sQ_add, sQ_neg, sQ_add]
    rfl
  rw [e, sQ_diag N (fun k l => ratR.add (dl k l) (ratR.neg (ratR.add (A k l).1 (A k l).1))), d, fro_dg]
  generalize sQ N (fun k => dgB N A k) = x
  generalize nQ N = n
  generalize rtr N A = t
  lib_ring

/-- the six squares of the four-term inequality -/
def s6r (a b c d : Q) : Q :=
  ratR.add (ratR.add (ratR.add (ratR.mul (ratR.add a (ratR.neg b)) (ratR.add a (ratR.neg b))) (ratR.mul (ratR.add a c) (ratR.add a c)))
      (ratR.add (ratR.mul (ratR.add a d) (ratR.add a d)) (ratR.mul (ratR.add b c) (ratR.add b c))))
    (ratR.add (ratR.mul (ratR.add b d) (ratR.add b d)) (ratR.mul (ratR.add c (ratR.neg d)) (ratR.add c (ratR.neg d))))

def s6 (x y z w : Q × Q) : Q := ratR.add (s6r x.1 y.1 z.1 w.1) (s6r x.2 y.2 z.2 w.2)

def four (x : Q) : Q := ratR.add (ratR.add x x) (ratR.add x x)

/-- x + y − z − w, entry by entry -/
def lin (X Y Z W : CQ) : CQ := fun i j =>
  (ratR.add (ratR.add (X i j).1 (Y i j).1) (ratR.neg (ratR.add (Z i j).1 (W i j).1)),
   ratR.add (ratR.add (X i j).2 (Y i j).2) (ratR.neg (ratR.add (Z i j).2 (W i j).2)))

theorem sum4 (N : Nat) (X Y Z W : CQ) :
    ratR.add (fro N (lin X Y Z W)) (sQ N (fun i => sQ N (fun j => s6 (X i j) (Y i j) (Z i j) (W i j)))) =
      four (ratR.add (ratR.add (fro N X) (fro N Y)) (ratR.add (fro N Z) (fro N W))) := by
  have t : sQ N (fun i => sQ N (fun j => ratR.add (ratR.add (nsq (X i j)) (nsq (Y i j))) (ratR.add (nsq (Z i j)) (nsq (W i j)))))
      = ratR.add (ratR.add (fro N X) (fro N Y)) (ratR.add (fro N Z) (fro N W)) := by
    rw [sQ_add2 N N (fun i j => ratR.add (nsq (X i j)) (nsq (Y i j))) (fun i j => ratR.add (nsq (Z i j)) (nsq (W i j))),
      sQ_add2 N N (fun i j => nsq (X i j)) (fun i j => nsq (Y i j)), sQ_add2 N N (fun i j => nsq (Z i j)) (fun i j => nsq (W i j))]
    rfl
  rw [← t]
  unfold four
  rw [← sQ_add2, ← sQ_add2]
  show ratR.add (sQ N (fun i => sQ N (fun j => nsq (lin X Y Z W i j)))) _ = _
  rw [← sQ_add2]
  refine sQ_ext N _ _ (fun i => sQ_ext N _ _ (fun j => ?_))
  unfold s6 s6r lin nsq
  try dsimp only
  generalize (X i j).1 = a; generalize (X i j).2 = a'
  generalize (Y i j).1 = b; generalize (Y i j).2 = b'
  generalize (Z i j).1 = c; generalize (Z i j).2 = c'
  generalize (W i j).1 = d; generalize (W i j).2 = d'
  lib_ring

theorem fro_lin (N : Nat) (A B C D : CQ) :
    fro N (qSub (qMul N A B) (qMul N D C)) = fro N (lin (qMul N A (m1 B)) (m1 A) (qMul N D (m1 C)) (m1 D)) := by
  refine sQ_ext N _ _ (fun i => sQ_ext_lt N _ _ (fun j hj => ?_))
  have a := mul_m1 N A B i j hj
  have b := mul_m1 N D C i j hj
  unfold lin qSub nsq
  try dsimp only
  rw [a.1, a.2, b.1, b.2]
  show _ = ratR.add (ratR.mul (ratR.add (ratR.add _ (ratR.add (A i j).1 (ratR.neg (dl i j)))) (ratR.neg (ratR.add _ (ratR.add (D i j).1 (ratR.neg (dl i j))))))
      (ratR.add (ratR.add _ (ratR.add (A i j).1 (ratR.neg (dl i j)))) (ratR.neg (ratR.add _ (ratR.add (D i j).1 (ratR.neg (dl i j)))))))
    (ratR.mul (ratR.add (ratR.add _ (A i j).2) (ratR.neg (ratR.add _ (D i j).2))) (ratR.add (ratR.add _ (A i j).2) (ratR.neg (ratR.add _ (D i j).2))))
  generalize (qMul N A B i j).1 = p; generalize (qMul N A B i j).2 = p'
  generalize (qMul N D C i j).1 = q; generalize (qMul N D C i j).2 = q'
  generalize (A i j).1 = u; generalize (A i j).2 = u'
  generalize (D i j).1 = v; generalize (D i j).2 = v'
  generalize dl i j = z
  lib_ring

/-- the unitarity defect in ‖A X‖² − ‖X‖² -/
def eS (N : Nat) (A X : CQ) : Q := sQ N (fun k => sQ N (fun l => eT (qMul N (qStar A) A) (qMul N X (qStar X)) k l))
def dS (N : Nat) (A : CQ) : Q := sQ N (fun k => dgB N A k)
/-- 2N − 2 Re tr A -/
def tV (N : Nat) (A : CQ) : Q := ratR.add (ratR.add (nQ N) (nQ N)) (ratR.neg (ratR.add (rtr N A) (rtr N A)))

/-- **the identity at every point** -/
theorem tri_val (N : Nat) (A B C D : CQ) (g : Q)
    (hg : g = ratR.add (fro N (qSub (qMul N A B) (qMul N D C))) (ratR.add (ratR.neg (defP N A B)) (ratR.neg (defP N D C)))) :
    ratR.add (four (ratR.add (ratR.add (tV N A) (tV N B)) (ratR.add (tV N C) (tV N D)))) (ratR.neg g) =
      ratR.add (sQ N (fun i => sQ N (fun j => s6 (qMul N A (m1 B) i j) (m1 A i j) (qMul N D (m1 C) i j) (m1 D i j))))
        (ratR.add (ratR.add (defP N A B) (defP N D C))
          (ratR.neg (four (ratR.add (ratR.add (eS N A (m1 B)) (eS N D (m1 C)))
            (ratR.add (ratR.add (dS N A) (dS N B)) (ratR.add (dS N C) (dS N D))))))) := by
  have s := sum4 N (qMul N A (m1 B)) (m1 A) (qMul N D (m1 C)) (m1 D)
  rw [← fro_lin, fro_mul_gap N A (m1 B), fro_mul_gap N D (m1 C), fro_m1 N A, fro_m1 N B, fro_m1 N C, fro_m1 N D] at s
  rw [hg]
  unfold eS dS tV
  generalize sQ N (fun i => sQ N (fun j => s6 (qMul N A (m1 B) i j) (m1 A i j) (qMul N D (m1 C) i j) (m1 D i j))) = S at s ⊢
  generalize fro N (qSub (qMul N A B) (qMul N D C)) = f at s ⊢
  generalize sQ N (fun k => sQ N (fun l => eT (qMul N (qStar A) A) (qMul N (m1 B) (qStar (m1 B))) k l)) = e1 at s ⊢
  generalize sQ N (fun k => sQ N (fun l => eT (qMul N (qStar D) D) (qMul N (m1 C) (qStar (m1 C))) k l)) = e2 at s ⊢
  generalize sQ N (fun k => dgB N A k) = da at s ⊢
  generalize sQ N (fun k => dgB N B k) = db at s ⊢
  generalize sQ N (fun k => dgB N C k) = dc at s ⊢
  generalize sQ N (fun k => dgB N D k) = dd at s ⊢
  generalize rtr N A = ta at s ⊢
  generalize rtr N B = tb at s ⊢
  generalize rtr N C = tc at s ⊢
  generalize rtr N D = td at s ⊢
  generalize nQ N = n at s ⊢
  generalize defP N A B = x
  generalize defP N D C = y
  have hf : f = ratR.add (ratR.add f S) (ratR.neg S) := by lib_ring
  rw [hf, s]
  unfold four
  lib_ring

/-! ## the codes -/

/-- the matrix of link b minus the identity -/
def lM (N b : Nat) : CM := fun i j => (mpSub (linkV N b i j).1 (mpC (dl i j)), (linkV N b i j).2)

theorem ev_lM (ρ : Nat → Q) (N b i j : Nat) : evCM ρ (lM N b) i j = m1 (Lv ρ N b) i j := by
  show (evP ρ (mpSub (linkV N b i j).1 (mpC (dl i j))), evP ρ (linkV N b i j).2) = (_, _)
  rw [evP_sub, evP_C]
  rfl

def s6c1 (a b c d : MP) : MP :=
  mpAdd (mpAdd (mpAdd (mpMul (mpSub a b) (mpSub a b)) (mpMul (mpAdd a c) (mpAdd a c)))
      (mpAdd (mpMul (mpAdd a d) (mpAdd a d)) (mpMul (mpAdd b c) (mpAdd b c))))
    (mpAdd (mpMul (mpAdd b d) (mpAdd b d)) (mpMul (mpSub c d) (mpSub c d)))

theorem ev_s6c1 (ρ : Nat → Q) (a b c d : MP) : evP ρ (s6c1 a b c d) = s6r (evP ρ a) (evP ρ b) (evP ρ c) (evP ρ d) := by
  unfold s6c1
  rw [evP_add, evP_add, evP_add, evP_add, evP_add, evP_mul, evP_mul, evP_mul, evP_mul, evP_mul, evP_mul, evP_sub, evP_sub, evP_add, evP_add,
    evP_add, evP_add]
  rfl

def s6c (N a b c d i j : Nat) : MP :=
  mpAdd (s6c1 (cmMul N (linkV N a) (lM N b) i j).1 (lM N a i j).1 (cmMul N (linkV N d) (lM N c) i j).1 (lM N d i j).1)
    (s6c1 (cmMul N (linkV N a) (lM N b) i j).2 (lM N a i j).2 (cmMul N (linkV N d) (lM N c) i j).2 (lM N d i j).2)

theorem ev_s6c (ρ : Nat → Q) (N a b c d i j : Nat) : evP ρ (s6c N a b c d i j) =
    s6 (qMul N (Lv ρ N a) (m1 (Lv ρ N b)) i j) (m1 (Lv ρ N a) i j) (qMul N (Lv ρ N d) (m1 (Lv ρ N c)) i j) (m1 (Lv ρ N d) i j) := by
  have e1 := ev_mul2 ρ N (linkV N a) (lM N b) (Lv ρ N a) (m1 (Lv ρ N b)) (fun _ _ => rfl) (ev_lM ρ N b) i j
  have e2 := ev_mul2 ρ N (linkV N d) (lM N c) (Lv ρ N d) (m1 (Lv ρ N c)) (fun _ _ => rfl) (ev_lM ρ N c) i j
  have e3 := ev_lM ρ N a i j
  have e4 := ev_lM ρ N d i j
  unfold s6c
  rw [evP_add, ev_s6c1, ev_s6c1, ← e1, ← e2, ← e3, ← e4]
  rfl

/-- the code of eT with a general second factor -/
def eC (N a : Nat) (M : CM) (k l : Nat) : MP :=
  mpSub (mpMul (HaarGenJ.shiftUp (a * (2 * N * N)) (uRe N k l)) (M l k).1) (mpMul (HaarGenJ.shiftUp (a * (2 * N * N)) (uIm N k l)) (M l k).2)

theorem ev_eC (ρ : Nat → Q) (N a : Nat) (M : CM) (Y : CQ) (hM : ∀ i j, evCM ρ M i j = Y i j) (k l : Nat) :
    evP ρ (eC N a M k l) = eT (qMul N (qStar (Lv ρ N a)) (Lv ρ N a)) Y k l := by
  show evP ρ (mpSub _ _) = _
  rw [evP_sub, evP_mul, evP_mul, HaarGenJ.evP_up, HaarGenJ.evP_up, ev_uRe, ev_uIm]
  have e1 : evP ρ (M l k).1 = (Y l k).1 := congrArg Prod.fst (hM l k)
  have e2 : evP ρ (M l k).2 = (Y l k).2 := congrArg Prod.snd (hM l k)
  rw [e1, e2]
  rfl

def eSC (N a b : Nat) : MP := sumR (fun k => sumR (fun l => eC N a (cmMul N (lM N b) (cmStar (lM N b))) k l) N) N

theorem ev_eSC (ρ : Nat → Q) (N a b : Nat) : evP ρ (eSC N a b) = eS N (Lv ρ N a) (m1 (Lv ρ N b)) :=
  (evP_sumR ρ _ N).trans (sQ_ext N _ _ (fun k => (evP_sumR ρ _ N).trans (sQ_ext N _ _ (fun l =>
    ev_eC ρ N a _ _ (ev_mul2 ρ N _ _ _ _ (ev_lM ρ N b) (ev_star2 ρ _ _ (ev_lM ρ N b))) k l))))

def dSC (N b : Nat) : MP := sumR (fun k => HaarGenJ.shiftUp (b * (2 * N * N)) (uRe N k k)) N

theorem ev_dSC (ρ : Nat → Q) (N b : Nat) : evP ρ (dSC N b) = dS N (Lv ρ N b) :=
  (evP_sumR ρ _ N).trans (sQ_ext N _ _ (fun k => ev_dg ρ N b k))

def fourC (F : MP) : MP := mpAdd (mpAdd F F) (mpAdd F F)

theorem ev_fourC (ρ : Nat → Q) (F : MP) : evP ρ (fourC F) = four (evP ρ F) := by
  unfold fourC
  rw [evP_add, evP_add]
  rfl

/-- 2N − 2 Re tr U_a -/
def tM (N a : Nat) : MP := mpSub (mpC (ratR.add (nQ N) (nQ N))) (mpAdd (rtrM N (linkV N a)) (rtrM N (linkV N a)))

theorem ev_tM (ρ : Nat → Q) (N a : Nat) : evP ρ (tM N a) = tV N (Lv ρ N a) := by
  have e : evP ρ (rtrM N (linkV N a)) = rtr N (Lv ρ N a) := evP_sumR ρ _ N
  unfold tM
  rw [evP_sub, evP_C, evP_add, e]
  rfl

/-- 4 Σ_l (2N − 2 Re tr U_l) − (2N − 2 Re tr P) -/
def triM (N a b c d : Nat) : MP := mpSub (fourC (mpAdd (mpAdd (tM N a) (tM N b)) (mpAdd (tM N c) (tM N d)))) (gapM N a b c d)

def sqM (N a b c d : Nat) : MP := sumR (fun i => sumR (fun j => s6c N a b c d i j) N) N

def jM (N a b c d : Nat) : MP :=
  mpSub (mpAdd (defM N a b) (defM N d c)) (fourC (mpAdd (mpAdd (eSC N a b) (eSC N d c)) (mpAdd (mpAdd (dSC N a) (dSC N b)) (mpAdd (dSC N c) (dSC N d)))))

theorem tri_split (ρ : Nat → Q) (N a b c d : Nat) :
    evP ρ (triM N a b c d) = ratR.add (evP ρ (sqM N a b c d)) (evP ρ (jM N a b c d)) := by
  have hs : evP ρ (sqM N a b c d) = sQ N (fun i => sQ N (fun j => s6 (qMul N (Lv ρ N a) (m1 (Lv ρ N b)) i j) (m1 (Lv ρ N a) i j)
      (qMul N (Lv ρ N d) (m1 (Lv ρ N c)) i j) (m1 (Lv ρ N d) i j))) :=
    (evP_sumR ρ _ N).trans (sQ_ext N _ _ (fun i => (evP_sumR ρ _ N).trans (sQ_ext N _ _ (fun j => ev_s6c ρ N a b c d i j))))
  have hg : evP ρ (gapM N a b c d) = _ := (gap_split ρ N a b c d).trans (by rw [ev_sosD, ev_Jm])
  have t := tri_val N (Lv ρ N a) (Lv ρ N b) (Lv ρ N c) (Lv ρ N d) _ hg
  rw [hs]
  unfold triM jM
  rw [evP_sub, evP_sub, ev_fourC, ev_fourC, evP_add, evP_add, evP_add, evP_add, evP_add, evP_add, evP_add, evP_add, evP_add, ev_tM, ev_tM, ev_tM, ev_tM,
    ev_defM, ev_defM, ev_eSC, ev_eSC, ev_dSC, ev_dSC, ev_dSC, ev_dSC]
  exact t

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

theorem ideal_eSC (n a b : Nat) (ha : a < n) : HaarGenJ.IdealE G n (eSC G.N a b) :=
  ideal_sumR G n _ G.N (fun k hk => ideal_sumR G n _ G.N (fun l hl =>
    ideal_sub G n _ _
      (HaarGenE.ideal_mul G n _ _ (ideal_base G n a _ (mem_uRe G k l hk hl) (only_uRe G.N k l hk hl) ha))
      (HaarGenE.ideal_mul G n _ _ (ideal_base G n a _ (mem_uIm G k l hk hl) (only_uIm G.N k l hk hl) ha))))

theorem ideal_dSC (n b : Nat) (hb : b < n) : HaarGenJ.IdealE G n (dSC G.N b) :=
  ideal_sumR G n _ G.N (fun k hk => ideal_base G n b _ (mem_uRe G k k hk hk) (only_uRe G.N k k hk hk) hb)

theorem ideal_jM (n a b c d : Nat) (ha : a < n) (hb : b < n) (hc : c < n) (hd : d < n) : HaarGenJ.IdealE G n (jM G.N a b c d) := by
  have k := HaarGenE.ideal_app G n _ _ (HaarGenE.ideal_app G n _ _ (ideal_eSC G n a b ha) (ideal_eSC G n d c hd))
    (HaarGenE.ideal_app G n _ _ (HaarGenE.ideal_app G n _ _ (ideal_dSC G n a ha) (ideal_dSC G n b hb))
      (HaarGenE.ideal_app G n _ _ (ideal_dSC G n c hc) (ideal_dSC G n d hd)))
  have kk := HaarGenE.ideal_app G n _ _ k k
  exact ideal_sub G n _ _ (HaarGenE.ideal_app G n _ _ (ideal_defM G n a b ha hb) (ideal_defM G n d c hd hc)) (HaarGenE.ideal_app G n _ _ kk kk)

include hh in
theorem cert_sumR (n : Nat) (f : Nat → MP) (hf : ∀ k, (HaarGenE.haarGen G h hh n).Cert (f k)) : ∀ m, (HaarGenE.haarGen G h hh n).Cert (sumR f m)
  | 0 => (HaarGenE.haarGen G h hh n).cert_ext ((HaarGenE.haarGen G h hh n).const ratR.zero) _ (fun y =>
      (HaarGenE.haarGen G h hh n).ev_const ratR.zero y) ((HaarGenE.haarGen G h hh n).cert_const _ (ratO.le_refl _))
  | m + 1 => (HaarGenE.haarGen G h hh n).cert_add _ _ (cert_sumR n f hf m) (hf m)

theorem cert_s6c1 (n : Nat) (a b c d : MP) : (HaarGenE.haarGen G h hh n).Cert (s6c1 a b c d) :=
  let H := HaarGenE.haarGen G h hh n
  H.cert_add _ _ (H.cert_add _ _ (H.cert_add _ _ (H.cert_sq (mpSub a b)) (H.cert_sq (mpAdd a c)))
      (H.cert_add _ _ (H.cert_sq (mpAdd a d)) (H.cert_sq (mpAdd b c))))
    (H.cert_add _ _ (H.cert_sq (mpAdd b d)) (H.cert_sq (mpSub c d)))

theorem cert_ideal (n : Nat) (J : MP) (hJ : HaarGenJ.IdealE G n J) : (HaarGenE.haarGen G h hh n).Cert J :=
  ⟨[], J, (fun _ he => nomatch he), hJ, fun y => by
    show HaarGenI.evC G.N J y = ratR.add ratR.zero (HaarGenI.evC G.N J y)
    generalize HaarGenI.evC G.N J y = x
    lib_ring⟩

/-- **2N − 2 Re tr P ≤ 4 Σ_l (2N − 2 Re tr U_l), certified, for every gauge group** -/
theorem link_tri (n a b c d : Nat) (ha : a < n) (hb : b < n) (hc : c < n) (hd : d < n) :
    (HaarGenE.haarGen G h hh n).Cert (triM G.N a b c d) :=
  (HaarGenE.haarGen G h hh n).cert_ext (mpAdd (sqM G.N a b c d) (jM G.N a b c d)) _
    (fun y => ((HaarGenE.haarGen G h hh n).ev_add (sqM G.N a b c d) (jM G.N a b c d) y).trans (tri_split _ G.N a b c d).symm)
    ((HaarGenE.haarGen G h hh n).cert_add _ _
      (cert_sumR G h hh n _ (fun _ => cert_sumR G h hh n _ (fun _ => (HaarGenE.haarGen G h hh n).cert_add _ _ (cert_s6c1 G h hh n _ _ _ _) (cert_s6c1 G h hh n _ _ _ _)) G.N) G.N)
      (cert_ideal G h hh n _ (ideal_jM G n a b c d ha hb hc hd)))

end

end LinkTri

#print axioms LinkTri.fro_m1
#print axioms LinkTri.sum4
#print axioms LinkTri.tri_val
#print axioms LinkTri.tri_split
#print axioms LinkTri.link_tri
