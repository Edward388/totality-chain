/-
  stmt/clay/HaarPos — T45C-c4: the positivity axiom of HaarOK SU2 haarSU2 (haar_pos): h(p² + q²) ≥ 0.
  Route: h(p²) = momP(P²) for the quaternion substitution P of p (MPIdent.momP_peq), = WL(A · A) for the Gaussian term
  list A = conv P (HaarGM).  Split A by the parity of the degree against a bound D; a term t of degree d_t with
  d_t + 2 j_t = T (T = D or D − 1) is homogenised to t · |x|^{2 j_t}.  Inside one class the normalised pairing equals
  wq(2T) · G(t |x|^{2 j_t} · s |x|^{2 j_s})  (pair, wq_rel: G(Q |x|²) = (deg Q + 4) G(Q) and denF(K + 1) = (2K + 4) denF K),
  so WL(A_T · A_T) = wq(2T) · G(H_T²) ≥ 0 by ym/GaussPos.gauss_pos; pairs across the classes have odd total degree, hence
  a zero Gaussian moment.  Lean 4 core only, no axioms.
-/
import stmt.clay.HaarGM
import stmt.clay.HaarLin
import stmt.clay.MPIdent
import stmt.clay.MomRec
import stmt.clay.RatORing
import stmt.clay.Normalize
import ym.GaussPos
import ym.GaussSphere
import ym.SU2CharExp

namespace Open.YangMillsC.HaarPos

open LibRat Open.YangMills Open.YangMillsC LibRing Open.YangMillsC.AltFact Gauss GaussPoly GaussSubst GaussSphere
open Open.YangMillsC.HaarGM Open.YangMillsC.RatORing SU2Char

/-! ## natural-number facts -/

theorem ble_true : ∀ a b : Nat, a ≤ b → Nat.ble a b = true
  | 0, _, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | a + 1, b + 1, h => ble_true a b (Nat.le_of_succ_le_succ h)

theorem le_cases {i n : Nat} (h : i ≤ n) : i = n ∨ i < n := by
  cases h with
  | refl => exact Or.inl rfl
  | step h => exact Or.inr (Nat.lt_succ_of_le h)

/-- the half gap from k up to D (or D − 1) -/
def hg (k : Nat) : Nat → Nat
  | 0 => 0
  | 1 => 0
  | D + 2 => cond (Nat.ble (k + 2) (D + 2)) (hg k D + 1) 0

theorem hg_spec : ∀ D k, k ≤ D → k + 2 * hg k D = D ∨ k + 2 * hg k D + 1 = D
  | 0, k, h => by rw [Nat.eq_zero_of_le_zero h]; exact Or.inl rfl
  | 1, k, h => by
    rcases le_cases h with e | e
    · rw [e]; exact Or.inl rfl
    · rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ e)]; exact Or.inr rfl
  | D + 2, k, h => by
    show k + 2 * cond (Nat.ble (k + 2) (D + 2)) (hg k D + 1) 0 = D + 2 ∨
      k + 2 * cond (Nat.ble (k + 2) (D + 2)) (hg k D + 1) 0 + 1 = D + 2
    cases hb : Nat.ble (k + 2) (D + 2) with
    | true =>
      have hk : k ≤ D := Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_ble_eq_true hb))
      rcases hg_spec D k hk with e | e
      · left; show k + 2 * (hg k D + 1) = D + 2
        generalize hg k D = g at e ⊢; rw [← e]; lib_nat
      · right; show k + 2 * (hg k D + 1) + 1 = D + 2
        generalize hg k D = g at e ⊢; rw [← e]; lib_nat
    | false =>
      rcases le_cases h with e | e
      · rw [e]; exact Or.inl rfl
      · rcases le_cases (Nat.le_of_lt_succ e) with e' | e'
        · rw [e']; exact Or.inr rfl
        · have := ble_true (k + 2) (D + 2) (Nat.succ_le_succ (Nat.succ_le_succ (Nat.le_of_lt_succ e')))
          rw [hb] at this; exact absurd this (by decide)

theorem two_s (z : Nat) : z + 1 + (z + 1) = z + z + 2 := by lib_nat

theorem half_ex (y : Nat) : ∀ x z : Nat, x + 2 * y = z + z → ∃ k, x = k + k ∧ k + y = z := by
  induction y with
  | zero => intro x z h; exact ⟨z, h, rfl⟩
  | succ y ih =>
    intro x z h
    cases z with
    | zero => exact absurd h (fun e => Nat.noConfusion e)
    | succ z =>
      obtain ⟨k, hk, e⟩ := ih x z (Nat.succ.inj (Nat.succ.inj (h.trans (two_s z))))
      exact ⟨k, hk, congrArg Nat.succ e⟩

theorem ev_dbl : ∀ z : Nat, evenB (z + z) = true
  | 0 => rfl
  | z + 1 => by rw [show z + 1 + (z + 1) = (z + z) + 2 by lib_nat]; exact ev_dbl z

theorem ev_add2 (x : Nat) : ∀ y : Nat, evenB (x + 2 * y) = evenB x
  | 0 => rfl
  | y + 1 => ev_add2 x y

theorem ev_succ : ∀ n : Nat, evenB (n + 1) = !evenB n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => ev_succ n

theorem odd_of {x y z : Nat} (h : x + 2 * y + 1 = z + z) : evenB x = false := by
  have e : evenB (x + 2 * y + 1) = true := by rw [h]; exact ev_dbl z
  rw [ev_succ, ev_add2] at e
  cases hx : evenB x with
  | false => rfl
  | true => rw [hx] at e; exact absurd e (by decide)

theorem GM_odd : ∀ e : List Nat, evenB (sumL e) = false → GM e = 0
  | [], h => absurd h (by decide)
  | a :: e, h => by
    show gm a * GM e = 0
    rcases par a with ⟨_, _, a3⟩ | ⟨_, a2⟩
    · have s : a + sumL e = sumL e + 2 * halfN a := by
        rw [show sumL e + 2 * halfN a = (halfN a + halfN a) + sumL e by lib_nat, ← a3]
      have h' : evenB (a + sumL e) = false := h
      rw [s, ev_add2] at h'
      rw [GM_odd e h']; rfl
    · rw [a2]; exact Nat.zero_mul _

/-- Π_{i<j} (d + 2 i + 4) -/
def pf (d : Nat) : Nat → Nat
  | 0 => 1
  | j + 1 => pf d j * (d + 2 * j + 4)

theorem pf_pos (d : Nat) : ∀ j, ∃ m, pf d j = m + 1
  | 0 => ⟨0, rfl⟩
  | j + 1 => by
    obtain ⟨m, hm⟩ := pf_pos d j
    exact ⟨(m + 1) * (d + 2 * j + 3) + m, by show pf d j * (d + 2 * j + 4) = _; rw [hm]; lib_nat⟩

theorem denF_add (k : Nat) : ∀ j, denF (k + j) = denF k * pf (k + k) j
  | 0 => (Nat.mul_one _).symm
  | j + 1 => by
    show (2 * (k + j) + 4) * denF (k + j) = denF k * (pf (k + k) j * (k + k + 2 * j + 4))
    rw [denF_add k j]; lib_nat

/-! ## rational facts -/

theorem cN_q : ∀ n : Nat, cN ratR n = qN n
  | 0 => rfl
  | n + 1 => by
    show ratR.add ratR.one (LibRing.castN ratR n) = qN (n + 1)
    rw [qN_succ, show LibRing.castN ratR n = qN n from cN_q n]; lib_ring

theorem qN_ne' {n : Nat} (h : ∃ m, n = m + 1) : qN n ≠ ratR.zero := by
  obtain ⟨m, hm⟩ := h; rw [hm]; exact qN_ne m

theorem inv3 (d b a : Q) (hd : d ≠ ratR.zero) (hb : b ≠ ratR.zero) (ha : a ≠ ratR.zero) :
    ratR.mul (invQ (ratR.mul (ratR.mul d b) a)) (ratR.mul a b) = invQ d := by
  have hw : ratR.mul (ratR.mul d b) a ≠ ratR.zero := Normalize.mul_ne (Normalize.mul_ne hd hb) ha
  have i1 : ratR.mul (ratR.mul (ratR.mul d b) a) (invQ (ratR.mul (ratR.mul d b) a)) = ratR.one := ratOF.mul_inv _ hw
  have i2 : ratR.mul d (invQ d) = ratR.one := ratOF.mul_inv _ hd
  calc ratR.mul (invQ (ratR.mul (ratR.mul d b) a)) (ratR.mul a b)
      = ratR.mul (ratR.mul (invQ (ratR.mul (ratR.mul d b) a)) (ratR.mul a b)) (ratR.mul d (invQ d)) := by
        rw [i2]; lib_ring
    _ = ratR.mul (ratR.mul (ratR.mul (ratR.mul d b) a) (invQ (ratR.mul (ratR.mul d b) a))) (invQ d) := by
        generalize invQ (ratR.mul (ratR.mul d b) a) = w; generalize invQ d = v; lib_ring
    _ = invQ d := by rw [i1]; lib_ring

theorem wq_dbl (k : Nat) : wq (k + k) = invQ (qN (denF k)) := by
  show invQ (qN (denF (halfN (k + k)))) = _; rw [half_dbl]

/-- the scalar identity behind the homogenisation -/
theorem wq_rel (d a b T : Nat) (h : d + 2 * (b + a) = T + T) :
    wq d = ratR.mul (wq (T + T)) (ratR.mul (cN ratR (pf (d + 2 * b) a)) (cN ratR (pf d b))) := by
  obtain ⟨k, hk, e⟩ := half_ex (b + a) d T h
  rw [hk, ← e, wq_dbl, wq_dbl, cN_q, cN_q,
    show k + (b + a) = (k + b) + a by lib_nat, denF_add, denF_add,
    show (k + b) + (k + b) = k + k + 2 * b by lib_nat, qN_mul, qN_mul]
  exact (inv3 _ _ _ (MomRec.den_ne k) (qN_ne' (pf_pos _ b)) (qN_ne' (pf_pos _ a))).symm

/-! ## the Gaussian side -/

def Pw (j : Nat) : List (Term Q) := powP ratR 4 (r2 ratR 4) j

theorem hom_len : ∀ {d : Nat} (U : List (Term Q)), HomP 4 d U → LenP 4 U
  | _, [], _ => trivial
  | _, _ :: U, h => ⟨h.1, hom_len U h.2.2⟩

theorem Gp_one : ∀ U : List (Term Q), LenP 4 U → Gp ratR (mulP ratR U (one ratR 4)) = Gp ratR U
  | [], _ => rfl
  | t :: U, h => by
    show ratR.add (ratR.mul (ratR.mul t.1 ratR.one) (cN ratR (GM (addE t.2 (zerosL 4))))) (Gp ratR (mulP ratR U (one ratR 4))) =
      ratR.add (ratR.mul t.1 (cN ratR (GM t.2))) (Gp ratR U)
    rw [Gp_one U h.2]
    have z : addE t.2 (zerosL 4) = t.2 := by
      have := addE_zeros t.2; rw [h.1] at this; exact this
    rw [z]; lib_ring

theorem G_pow (d : Nat) (U : List (Term Q)) (hU : HomP 4 d U) :
    ∀ j, Gp ratR (mulP ratR U (Pw j)) = ratR.mul (cN ratR (pf d j)) (Gp ratR U)
  | 0 => by
    show Gp ratR (mulP ratR U (one ratR 4)) = ratR.mul (cN ratR 1) (Gp ratR U)
    rw [Gp_one U (hom_len U hU)]
    show _ = ratR.mul (ratR.add ratR.one ratR.zero) (Gp ratR U); lib_ring
  | j + 1 => by
    show Gp ratR (mulP ratR U (mulP ratR (Pw j) (r2 ratR 4))) = ratR.mul (cN ratR (pf d j * (d + 2 * j + 4))) (Gp ratR U)
    rw [Gp_mulP, ← Bf_assoc, ← Gp_mulP,
      Gp_mul_r2 ratR 4 (d + 2 * j) _ (hom_mulP ratR 4 d (2 * j) (Pw j) (hom_pow ratR 4 j) U hU), G_pow d U hU j, SU2CharExp.cN_mul ratR (pf d j) (d + 2 * j + 4)]
    lib_ring

theorem mulT_assoc (s t p : Term Q) : mulT ratR s (mulT ratR t p) = mulT ratR (mulT ratR s t) p := by
  show (ratR.mul s.1 (ratR.mul t.1 p.1), addE s.2 (addE t.2 p.2)) = (ratR.mul (ratR.mul s.1 t.1) p.1, addE (addE s.2 t.2) p.2)
  rw [addE_assoc, show ratR.mul s.1 (ratR.mul t.1 p.1) = ratR.mul (ratR.mul s.1 t.1) p.1 by lib_ring]

theorem map_mm (s t : Term Q) : ∀ P : List (Term Q),
    (P.map (mulT ratR t) ++ []).map (mulT ratR s) ++ [] = P.map (mulT ratR (mulT ratR s t)) ++ []
  | [] => rfl
  | p :: P => by
    show mulT ratR s (mulT ratR t p) :: ((P.map (mulT ratR t) ++ []).map (mulT ratR s) ++ []) =
      mulT ratR (mulT ratR s t) p :: (P.map (mulT ratR (mulT ratR s t)) ++ [])
    rw [mulT_assoc, map_mm s t P]

theorem single_mul (s t : Term Q) (P : List (Term Q)) :
    mulP ratR [s] (mulP ratR [t] P) = mulP ratR [mulT ratR s t] P := map_mm s t P

theorem len_addE : ∀ α β : List Nat, α.length = β.length → (addE α β).length = α.length
  | [], _, h => h.symm
  | _ :: _, [], h => rfl
  | _ :: α, _ :: β, h => congrArg Nat.succ (len_addE α β (Nat.succ.inj h))

/-- **the pairing of two homogenised terms** -/
theorem pair (s t : Term Q) (hs : s.2.length = 4) (ht : t.2.length = 4) (a b : Nat) :
    Bf ratR (mulP ratR [s] (Pw a)) (mulP ratR [t] (Pw b)) =
      ratR.mul (cN ratR (pf (sumL s.2 + sumL t.2 + 2 * b) a)) (ratR.mul (cN ratR (pf (sumL s.2 + sumL t.2) b))
        (ratR.mul (ratR.mul s.1 t.1) (cN ratR (GM (addE s.2 t.2))))) := by
  have hu : HomP 4 (sumL s.2 + sumL t.2) [mulT ratR s t] :=
    ⟨by show (addE s.2 t.2).length = 4; rw [len_addE _ _ (by rw [hs, ht]), hs], sum_addE s.2 t.2, trivial⟩
  rw [Bf_mulP_swap, Bf_assoc, single_mul, Bf_comm, ← Gp_mulP,
    G_pow _ _ (hom_mulP ratR 4 _ (2 * b) (Pw b) (hom_pow ratR 4 b) _ hu) a, G_pow _ _ hu b]
  show ratR.mul _ (ratR.mul _ (ratR.add (ratR.mul (ratR.mul s.1 t.1) (cN ratR (GM (addE s.2 t.2)))) ratR.zero)) = _
  lib_ring

/-! ## the normalised pairing on term lists -/

def pv (s t : Term Q) : Q := mulQ (mulQ s.1 t.1) (mulQ (qN (GM (addE s.2 t.2))) (wq (sumL (addE s.2 t.2))))

def WR (s : Term Q) : List (Term Q) → Q
  | [] => zeroQ
  | t :: B => addQ (pv s t) (WR s B)

def WP : List (Term Q) → List (Term Q) → Q
  | [], _ => zeroQ
  | s :: A, B => addQ (WR s B) (WP A B)

theorem WL_app : ∀ (p q : List (Term Q)), WL (p ++ q) = addQ (WL p) (WL q)
  | [], q => by show WL q = ratR.add ratR.zero (WL q); lib_ring
  | t :: r, q => by
    show ratR.add (ratR.mul t.1 (ratR.mul (qN (GM t.2)) (wq (sumL t.2)))) (WL (r ++ q)) =
      ratR.add (ratR.add (ratR.mul t.1 (ratR.mul (qN (GM t.2)) (wq (sumL t.2)))) (WL r)) (WL q)
    rw [WL_app r q]
    show ratR.add (ratR.mul t.1 (ratR.mul (qN (GM t.2)) (wq (sumL t.2)))) (ratR.add (WL r) (WL q)) = _
    lib_ring

theorem WL_map (s : Term Q) : ∀ B : List (Term Q), WL (B.map (mulT ratR s)) = WR s B
  | [] => rfl
  | t :: B => by
    show addQ (mulQ (ratR.mul s.1 t.1) (mulQ (qN (GM (addE s.2 t.2))) (wq (sumL (addE s.2 t.2))))) (WL (B.map (mulT ratR s))) =
      addQ (pv s t) (WR s B)
    rw [WL_map s B]; rfl

theorem WL_mulP (B : List (Term Q)) : ∀ A : List (Term Q), WL (mulP ratR A B) = WP A B
  | [] => rfl
  | s :: A => by
    show WL (B.map (mulT ratR s) ++ mulP ratR A B) = addQ (WR s B) (WP A B)
    rw [WL_app, WL_map, WL_mulP B A]

/-! ## one class: a common target degree T -/

def Hc (jf : Term Q → Nat) : List (Term Q) → List (Term Q)
  | [] => []
  | t :: A => mulP ratR [t] (Pw (jf t)) ++ Hc jf A

def Cls (jf : Term Q → Nat) (T : Nat) (A : List (Term Q)) : Prop :=
  ∀ t, t ∈ A → t.2.length = 4 ∧ sumL t.2 + 2 * jf t = T

theorem cls_tail {jf : Term Q → Nat} {T : Nat} {t : Term Q} {A : List (Term Q)} (h : Cls jf T (t :: A)) : Cls jf T A :=
  fun s hs => h s (List.Mem.tail _ hs)

theorem Bf_app_r (X Y1 Y2 : List (Term Q)) : Bf ratR X (Y1 ++ Y2) = ratR.add (Bf ratR X Y1) (Bf ratR X Y2) := by
  rw [Bf_comm ratR X, Bf_app_l, Bf_comm ratR Y1 X, Bf_comm ratR Y2 X]

theorem pv_eq (s t : Term Q) (a b T : Nat) (hs : s.2.length = 4 ∧ sumL s.2 + 2 * a = T)
    (ht : t.2.length = 4 ∧ sumL t.2 + 2 * b = T) :
    pv s t = ratR.mul (wq (T + T)) (Bf ratR (mulP ratR [s] (Pw a)) (mulP ratR [t] (Pw b))) := by
  rw [pair s t hs.1 ht.1 a b]
  have h : sumL s.2 + sumL t.2 + 2 * (b + a) = T + T := by
    rw [show sumL s.2 + sumL t.2 + 2 * (b + a) = (sumL s.2 + 2 * a) + (sumL t.2 + 2 * b) by lib_nat, hs.2, ht.2]
  show ratR.mul (ratR.mul s.1 t.1) (ratR.mul (qN (GM (addE s.2 t.2))) (wq (sumL (addE s.2 t.2)))) = _
  rw [sum_addE, wq_rel _ a b T h, cN_q (GM (addE s.2 t.2))]
  lib_ring

theorem cls_row (jf : Term Q → Nat) (T : Nat) (s : Term Q) (hs : s.2.length = 4 ∧ sumL s.2 + 2 * jf s = T) :
    ∀ B, Cls jf T B → WR s B = ratR.mul (wq (T + T)) (Bf ratR (mulP ratR [s] (Pw (jf s))) (Hc jf B))
  | [], _ => by
    show ratR.zero = ratR.mul (wq (T + T)) (Bf ratR (mulP ratR [s] (Pw (jf s))) [])
    rw [Bf_comm]; show ratR.zero = ratR.mul _ ratR.zero; lib_ring
  | t :: B, hB => by
    show ratR.add (pv s t) (WR s B) = ratR.mul (wq (T + T)) (Bf ratR (mulP ratR [s] (Pw (jf s))) (mulP ratR [t] (Pw (jf t)) ++ Hc jf B))
    rw [Bf_app_r, cls_row jf T s hs B (cls_tail hB), pv_eq s t (jf s) (jf t) T hs (hB t (List.Mem.head _))]
    lib_ring

theorem cls_eq (jf : Term Q → Nat) (T : Nat) (B : List (Term Q)) (hB : Cls jf T B) :
    ∀ A, Cls jf T A → WP A B = ratR.mul (wq (T + T)) (Bf ratR (Hc jf A) (Hc jf B))
  | [], _ => by show ratR.zero = ratR.mul _ ratR.zero; lib_ring
  | s :: A, hA => by
    show ratR.add (WR s B) (WP A B) = ratR.mul (wq (T + T)) (Bf ratR (mulP ratR [s] (Pw (jf s)) ++ Hc jf A) (Hc jf B))
    rw [Bf_app_l, cls_row jf T s (hA s (List.Mem.head _)) B hB, cls_eq jf T B hB A (cls_tail hA)]
    lib_ring

theorem len_Hc (jf : Term Q → Nat) {T : Nat} : ∀ A, Cls jf T A → LenP 4 (Hc jf A)
  | [], _ => trivial
  | t :: A, h => lenP_app 4 _ _
      (lenP_mulP ratR 4 _ (lenP_pow ratR 4 _ (hom_len _ (hom_r2F ratR 4 4 (Nat.le_refl 4))) _) [t] ⟨(h t (List.Mem.head _)).1, trivial⟩)
      (len_Hc jf A (cls_tail h))

theorem nn_wq (s : Nat) : ratO.le ratR.zero (wq s) := by
  have hn : ratPos.nn (qN (denF (halfN s))) := nn_normQ _ ⟨_, rfl⟩
  have hi : ratPos.nn (invQ (qN (denF (halfN s)))) := LibOF.nn_inv ratR ratPos ratOF _ hn (MomRec.den_ne _)
  show ratPos.nn (LibRing.sub ratR (invQ (qN (denF (halfN s)))) ratR.zero)
  exact nn_of_eq (by unfold LibRing.sub; lib_ring) hi

theorem cls_nn (jf : Term Q → Nat) (T : Nat) (A : List (Term Q)) (hA : Cls jf T A) : ratO.le ratR.zero (WP A A) := by
  rw [cls_eq jf T A hA A hA, ← Gp_mulP]
  exact ratO.mul_nonneg _ _ (nn_wq _) (GaussPos.gauss_pos ratR ratO 4 _ (len_Hc jf A hA))

/-! ## the two classes -/

def jf (D : Nat) (t : Term Q) : Nat := hg (sumL t.2) D

def isE (D : Nat) (t : Term Q) : Bool := Nat.beq (sumL t.2 + 2 * jf D t) D

def fE (D : Nat) : List (Term Q) → List (Term Q)
  | [] => []
  | t :: A => cond (isE D t) (t :: fE D A) (fE D A)

def fO (D : Nat) : List (Term Q) → List (Term Q)
  | [] => []
  | t :: A => cond (isE D t) (fO D A) (t :: fO D A)

theorem mem_or {α : Type} {f a : α} {l : List α} (h : f ∈ a :: l) : f = a ∨ f ∈ l := by
  cases h with
  | head => exact Or.inl rfl
  | tail _ h => exact Or.inr h

theorem mem_fE (D : Nat) : ∀ (A : List (Term Q)) (t : Term Q), t ∈ fE D A → t ∈ A ∧ isE D t = true
  | [], _, h => nomatch h
  | s :: A, t, h => by
    have h' : t ∈ cond (isE D s) (s :: fE D A) (fE D A) := h
    cases hb : isE D s with
    | true =>
      rw [hb] at h'
      rcases mem_or h' with e | h''
      · rw [e]; exact ⟨List.Mem.head _, hb⟩
      · have r := mem_fE D A t h''; exact ⟨List.Mem.tail _ r.1, r.2⟩
    | false =>
      rw [hb] at h'
      have r := mem_fE D A t h'; exact ⟨List.Mem.tail _ r.1, r.2⟩

theorem mem_fO (D : Nat) : ∀ (A : List (Term Q)) (t : Term Q), t ∈ fO D A → t ∈ A ∧ isE D t = false
  | [], _, h => nomatch h
  | s :: A, t, h => by
    have h' : t ∈ cond (isE D s) (fO D A) (s :: fO D A) := h
    cases hb : isE D s with
    | false =>
      rw [hb] at h'
      rcases mem_or h' with e | h''
      · rw [e]; exact ⟨List.Mem.head _, hb⟩
      · have r := mem_fO D A t h''; exact ⟨List.Mem.tail _ r.1, r.2⟩
    | true =>
      rw [hb] at h'
      have r := mem_fO D A t h'; exact ⟨List.Mem.tail _ r.1, r.2⟩

def Bnd (D : Nat) (A : List (Term Q)) : Prop := ∀ t, t ∈ A → t.2.length = 4 ∧ sumL t.2 ≤ D

theorem cls_E (D : Nat) (A : List (Term Q)) (hA : Bnd D A) : Cls (jf D) D (fE D A) := fun t ht => by
  have r := mem_fE D A t ht
  exact ⟨(hA t r.1).1, Nat.eq_of_beq_eq_true r.2⟩

theorem cls_O (D : Nat) (A : List (Term Q)) (hA : Bnd D A) : Cls (jf D) (Nat.pred D) (fO D A) := fun t ht => by
  have r := mem_fO D A t ht
  refine ⟨(hA t r.1).1, ?_⟩
  rcases hg_spec D (sumL t.2) (hA t r.1).2 with e | e
  · have : isE D t = true := by
      show Nat.beq (sumL t.2 + 2 * hg (sumL t.2) D) D = true
      rw [e]; exact MPIdent.beq_self D
    rw [r.2] at this; exact absurd this (by decide)
  · show sumL t.2 + 2 * hg (sumL t.2) D = Nat.pred D
    generalize hg (sumL t.2) D = g at e ⊢
    rw [← e] <;> rfl

theorem pv_cross (s t : Term Q) (D : Nat) (h : sumL s.2 + sumL t.2 + 2 * (jf D s + jf D t) + 1 = D + D) : pv s t = zeroQ := by
  have hz : GM (addE s.2 t.2) = 0 := GM_odd _ (by rw [sum_addE]; exact odd_of h)
  show ratR.mul (ratR.mul s.1 t.1) (ratR.mul (qN (GM (addE s.2 t.2))) (wq (sumL (addE s.2 t.2)))) = ratR.zero
  rw [hz]; show ratR.mul _ (ratR.mul ratR.zero _) = ratR.zero; lib_ring

theorem WP_zero : ∀ (A B : List (Term Q)), (∀ s, s ∈ A → ∀ t, t ∈ B → pv s t = zeroQ) → WP A B = zeroQ
  | [], _, _ => rfl
  | s :: A, B, h => by
    have row : ∀ B' : List (Term Q), (∀ t, t ∈ B' → pv s t = zeroQ) → WR s B' = zeroQ := by
      intro B'
      induction B' with
      | nil => intro _; rfl
      | cons t B' ih =>
        intro hB
        show ratR.add (pv s t) (WR s B') = ratR.zero
        rw [hB t (List.Mem.head _), ih (fun u hu => hB u (List.Mem.tail _ hu))]
        show ratR.add ratR.zero ratR.zero = ratR.zero; lib_ring
    show ratR.add (WR s B) (WP A B) = ratR.zero
    rw [row B (h s (List.Mem.head _)), WP_zero A B (fun s' hs' => h s' (List.Mem.tail _ hs'))]
    show ratR.add ratR.zero ratR.zero = ratR.zero; lib_ring

theorem WR_split (D : Nat) (s : Term Q) : ∀ B, WR s B = addQ (WR s (fE D B)) (WR s (fO D B))
  | [] => by show ratR.zero = ratR.add ratR.zero ratR.zero; lib_ring
  | t :: B => by
    show ratR.add (pv s t) (WR s B) =
      addQ (WR s (cond (isE D t) (t :: fE D B) (fE D B))) (WR s (cond (isE D t) (fO D B) (t :: fO D B)))
    rw [WR_split D s B]
    cases isE D t with
    | true =>
      show _ = ratR.add (ratR.add (pv s t) (WR s (fE D B))) (WR s (fO D B))
      show ratR.add (pv s t) (ratR.add (WR s (fE D B)) (WR s (fO D B))) = _; lib_ring
    | false =>
      show _ = ratR.add (WR s (fE D B)) (ratR.add (pv s t) (WR s (fO D B)))
      show ratR.add (pv s t) (ratR.add (WR s (fE D B)) (WR s (fO D B))) = _; lib_ring

theorem WP_split_r (D : Nat) (B : List (Term Q)) : ∀ A, WP A B = addQ (WP A (fE D B)) (WP A (fO D B))
  | [] => by show ratR.zero = ratR.add ratR.zero ratR.zero; lib_ring
  | s :: A => by
    show ratR.add (WR s B) (WP A B) = ratR.add (ratR.add (WR s (fE D B)) (WP A (fE D B))) (ratR.add (WR s (fO D B)) (WP A (fO D B)))
    rw [WR_split D s B, WP_split_r D B A]
    show ratR.add (ratR.add (WR s (fE D B)) (WR s (fO D B))) (ratR.add (WP A (fE D B)) (WP A (fO D B))) = _
    lib_ring

theorem WP_split_l (D : Nat) (B : List (Term Q)) : ∀ A, WP A B = addQ (WP (fE D A) B) (WP (fO D A) B)
  | [] => by show ratR.zero = ratR.add ratR.zero ratR.zero; lib_ring
  | s :: A => by
    show ratR.add (WR s B) (WP A B) =
      addQ (WP (cond (isE D s) (s :: fE D A) (fE D A)) B) (WP (cond (isE D s) (fO D A) (s :: fO D A)) B)
    rw [WP_split_l D B A]
    cases isE D s with
    | true =>
      show _ = ratR.add (ratR.add (WR s B) (WP (fE D A) B)) (WP (fO D A) B)
      show ratR.add (WR s B) (ratR.add (WP (fE D A) B) (WP (fO D A) B)) = _; lib_ring
    | false =>
      show _ = ratR.add (WP (fE D A) B) (ratR.add (WR s B) (WP (fO D A) B))
      show ratR.add (WR s B) (ratR.add (WP (fE D A) B) (WP (fO D A) B)) = _; lib_ring

/-- a degree bound -/
def DB : List (Term Q) → Nat
  | [] => 0
  | t :: A => sumL t.2 + DB A

theorem bnd_DB : ∀ A : List (Term Q), LenP 4 A → Bnd (DB A) A
  | [], _ => fun _ h => nomatch h
  | t :: A, h => fun s hs => by
    rcases mem_or hs with e | hs
    · rw [e]; exact ⟨h.1, Nat.le_add_right _ _⟩
    · have r := bnd_DB A h.2 s hs
      exact ⟨r.1, Nat.le_trans r.2 (Nat.le_add_left _ _)⟩

/-- **the normalised Gaussian pairing is positive on squares** -/
theorem pos_WL (A : List (Term Q)) (hA : LenP 4 A) : ratO.le ratR.zero (WL (mulP ratR A A)) := by
  let D := DB A
  have hb : Bnd D A := bnd_DB A hA
  have cE := cls_E D A hb
  have cO := cls_O D A hb
  have x1 : WP (fE D A) (fO D A) = zeroQ := WP_zero _ _ (fun s hs t ht => by
    have hs' := cE s hs
    have ht' := cO t ht
    apply pv_cross s t D
    rcases hg_spec D (sumL t.2) (hb t (mem_fO D A t ht).1).2 with e | e
    · have : isE D t = true := by
        show Nat.beq (sumL t.2 + 2 * hg (sumL t.2) D) D = true
        rw [e]; exact MPIdent.beq_self D
      rw [(mem_fO D A t ht).2] at this; exact absurd this (by decide)
    · have e1 : sumL s.2 + 2 * jf D s = D := hs'.2
      have e2 : sumL t.2 + 2 * jf D t + 1 = D := e
      rw [show sumL s.2 + sumL t.2 + 2 * (jf D s + jf D t) + 1 = (sumL s.2 + 2 * jf D s) + (sumL t.2 + 2 * jf D t + 1) by lib_nat,
        e1, e2])
  have x2 : WP (fO D A) (fE D A) = zeroQ := WP_zero _ _ (fun s hs t ht => by
    have ht' := cE t ht
    apply pv_cross s t D
    rcases hg_spec D (sumL s.2) (hb s (mem_fO D A s hs).1).2 with e | e
    · have : isE D s = true := by
        show Nat.beq (sumL s.2 + 2 * hg (sumL s.2) D) D = true
        rw [e]; exact MPIdent.beq_self D
      rw [(mem_fO D A s hs).2] at this; exact absurd this (by decide)
    · have e1 : sumL t.2 + 2 * jf D t = D := ht'.2
      have e2 : sumL s.2 + 2 * jf D s + 1 = D := e
      rw [show sumL s.2 + sumL t.2 + 2 * (jf D s + jf D t) + 1 = (sumL s.2 + 2 * jf D s + 1) + (sumL t.2 + 2 * jf D t) by lib_nat,
        e2, e1])
  rw [WL_mulP, WP_split_l D A A, WP_split_r D A (fE D A), WP_split_r D A (fO D A), x1, x2]
  have p1 := cls_nn (jf D) D _ cE
  have p2 := cls_nn (jf D) (Nat.pred D) _ cO
  have s := ratO.add_le_add _ _ _ _ p1 p2
  show ratO.le ratR.zero (ratR.add (ratR.add (WP (fE D A) (fE D A)) ratR.zero) (ratR.add ratR.zero (WP (fO D A) (fO D A))))
  exact nn_of_eq (by unfold LibRing.sub; lib_ring) s

/-- **T45C-c4: the positivity axiom of HaarOK SU2 haarSU2** -/
theorem haar_pos : ∀ p q, OnlyX SU2.N p → OnlyX SU2.N q → qle zeroQ (haarSU2 (mpAdd (mpMul p p) (mpMul q q))) := by
  have sq : ∀ p : MP, ratO.le ratR.zero (haarSU2 (mpMul p p)) := fun p => by
    have e : haarSU2 (mpMul p p) = momP (mpMul (subst quatSub p) (subst quatSub p)) :=
      MPIdent.momP_peq _ _ (MPIdent.vl_subst MPIdent.vl_quat _)
        (MPIdent.vl_mul (MPIdent.vl_subst MPIdent.vl_quat p) (MPIdent.vl_subst MPIdent.vl_quat p))
        (fun ρ => by rw [Lem.evP_subst, Lem.evP_mul, Lem.evP_mul, Lem.evP_subst])
    rw [e, momP_WL, conv_mul]
    exact pos_WL _ (len_conv _)
  intro p q _ _
  rw [HaarLin.haar_add]
  have s := ratO.add_le_add _ _ _ _ (sq p) (sq q)
  show ratO.le ratR.zero (ratR.add (haarSU2 (mpMul p p)) (haarSU2 (mpMul q q)))
  exact nn_of_eq (by unfold LibRing.sub; lib_ring) s

end Open.YangMillsC.HaarPos

#print axioms Open.YangMillsC.HaarPos.ble_true
#print axioms Open.YangMillsC.HaarPos.le_cases
#print axioms Open.YangMillsC.HaarPos.hg_spec
#print axioms Open.YangMillsC.HaarPos.two_s
#print axioms Open.YangMillsC.HaarPos.half_ex
#print axioms Open.YangMillsC.HaarPos.ev_dbl
#print axioms Open.YangMillsC.HaarPos.ev_add2
#print axioms Open.YangMillsC.HaarPos.ev_succ
#print axioms Open.YangMillsC.HaarPos.odd_of
#print axioms Open.YangMillsC.HaarPos.GM_odd
#print axioms Open.YangMillsC.HaarPos.pf_pos
#print axioms Open.YangMillsC.HaarPos.denF_add
#print axioms Open.YangMillsC.HaarPos.cN_q
#print axioms Open.YangMillsC.HaarPos.qN_ne'
#print axioms Open.YangMillsC.HaarPos.inv3
#print axioms Open.YangMillsC.HaarPos.wq_dbl
#print axioms Open.YangMillsC.HaarPos.wq_rel
#print axioms Open.YangMillsC.HaarPos.hom_len
#print axioms Open.YangMillsC.HaarPos.Gp_one
#print axioms Open.YangMillsC.HaarPos.G_pow
#print axioms Open.YangMillsC.HaarPos.mulT_assoc
#print axioms Open.YangMillsC.HaarPos.map_mm
#print axioms Open.YangMillsC.HaarPos.single_mul
#print axioms Open.YangMillsC.HaarPos.len_addE
#print axioms Open.YangMillsC.HaarPos.pair
#print axioms Open.YangMillsC.HaarPos.WL_app
#print axioms Open.YangMillsC.HaarPos.WL_map
#print axioms Open.YangMillsC.HaarPos.WL_mulP
#print axioms Open.YangMillsC.HaarPos.cls_tail
#print axioms Open.YangMillsC.HaarPos.Bf_app_r
#print axioms Open.YangMillsC.HaarPos.pv_eq
#print axioms Open.YangMillsC.HaarPos.cls_row
#print axioms Open.YangMillsC.HaarPos.cls_eq
#print axioms Open.YangMillsC.HaarPos.len_Hc
#print axioms Open.YangMillsC.HaarPos.nn_wq
#print axioms Open.YangMillsC.HaarPos.cls_nn
#print axioms Open.YangMillsC.HaarPos.mem_or
#print axioms Open.YangMillsC.HaarPos.mem_fE
#print axioms Open.YangMillsC.HaarPos.mem_fO
#print axioms Open.YangMillsC.HaarPos.cls_E
#print axioms Open.YangMillsC.HaarPos.cls_O
#print axioms Open.YangMillsC.HaarPos.pv_cross
#print axioms Open.YangMillsC.HaarPos.WP_zero
#print axioms Open.YangMillsC.HaarPos.WR_split
#print axioms Open.YangMillsC.HaarPos.WP_split_r
#print axioms Open.YangMillsC.HaarPos.WP_split_l
#print axioms Open.YangMillsC.HaarPos.bnd_DB
#print axioms Open.YangMillsC.HaarPos.pos_WL
#print axioms Open.YangMillsC.HaarPos.haar_pos
