/-
  ym/FormCo — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route b, the end): the form of a slice in explicit
  coordinates, with its centre.
    fld      a field of quaternions 1 + (w_{3l}, w_{3l+1}, w_{3l+2}) for lo ≤ l < hi and 1 at the other places
    Yc, Kc   the links are free outside the tree and the three closing links, the gauge transformation is free outside the root
    centre   **for all backgrounds with plaquettes near 1 there are a point c and a number r with 0 ≤ r and r, γ |c|² ≤ the value of the form at 0,
             and the form is Q0(w + c) + r with γ |w|² ≤ Q0(w)**: no hypothesis on the holonomies and none on the gap
  The coordinates of the tree and of the closing links are counted and do not enter.  γ comes from the side of the box (ym/FormGap).  The dependence
  of Q0 on the holonomies is not compared here.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.FormGap

namespace FormCo

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open YMChain UVRec
open TwistGap (H4 V3 qn qm qc nr)
open SheetSum (qo qa qg h4_ext)
open PlaqBack (cub rd)
open CurlMove (plq)
open LinkAbs (gt)
open GaussSum (sm)
open AffSq (Q0 z0 ln Ah ah_c mx)
open BoxAff (Fs)
open LineGap (db)
open BoxKer (cu)
open SliceTree (Pb Lb sL tL)
open TreeCurl (o3 sq2)
open FormGap (Qs Nm Mg)

/-- one coordinate block -/
def blk (o l : Nat) (w : Nat → Q) : H4 Q := ⟨ratR.one, ⟨w (o + (3 * l + 0)), w (o + (3 * l + 1)), w (o + (3 * l + 2))⟩⟩

/-- **a field with free places lo, …, hi − 1** -/
def fld (lo hi o l : Nat) : (Nat → Q) → H4 Q := match Nat.decLt l lo with
  | isTrue _ => fun _ => qo ratR
  | isFalse _ => match Nat.decLt l hi with
    | isTrue _ => blk o l
    | isFalse _ => fun _ => qo ratR

theorem idx (o l hi c n : Nat) (h : l < hi) (hc : c < 3) (hn : o + 3 * hi ≤ n) : o + (3 * l + c) < n :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc (3 * l)) (Nat.mul_le_mul_left 3 h)) o) hn

theorem ah_blk (o l hi n : Nat) (h : l < hi) (hn : o + 3 * hi ≤ n) : Ah n (blk o l) := ⟨fun y d k => by
    apply h4_ext <;>
    · dsimp only [blk, AffSq.mx, AffSq.ln, AffSq.z0, SheetSum.qa, SheetSum.qg, AffSq.qs, TwistGap.ad, TwistGap.ng, TwistGap.sc]
      lib_ring, fun y y' e => by
    unfold blk
    rw [e _ (idx o l hi 0 n h (Nat.succ_pos 2) hn), e _ (idx o l hi 1 n h (Nat.succ_lt_succ (Nat.succ_pos 1)) hn), e _ (idx o l hi 2 n h (Nat.lt_succ_self 2) hn)]⟩

theorem ah_fld (lo hi o n : Nat) (hn : o + 3 * hi ≤ n) (l : Nat) : Ah n (fld lo hi o l) := by
  unfold fld
  cases Nat.decLt l lo with
  | isTrue _ => exact ah_c _
  | isFalse _ =>
    cases Nat.decLt l hi with
    | isTrue h => exact ah_blk o l hi n h hn
    | isFalse _ => exact ah_c _

theorem fld_0 (lo hi o l : Nat) : fld lo hi o l z0 = qo ratR := by
  unfold fld
  cases Nat.decLt l lo with
  | isTrue _ => rfl
  | isFalse _ =>
    cases Nat.decLt l hi with
    | isTrue _ => rfl
    | isFalse _ => rfl

theorem fld_lo (lo hi o l : Nat) (h : l < lo) (w : Nat → Q) : (fld lo hi o l w).v = o3 := by
  unfold fld
  cases Nat.decLt l lo with
  | isTrue _ => rfl
  | isFalse g => exact absurd h g
theorem fld_hi (lo hi o l : Nat) (h : hi ≤ l) (w : Nat → Q) : (fld lo hi o l w).v = o3 := by
  unfold fld
  cases Nat.decLt l lo with
  | isTrue _ => rfl
  | isFalse _ =>
    cases Nat.decLt l hi with
    | isTrue g => exact absurd g (Nat.not_lt_of_le h)
    | isFalse _ => rfl
/-- the free places -/
theorem fld_in (lo hi o l : Nat) (h1 : lo ≤ l) (h2 : l < hi) : fld lo hi o l = blk o l := by
  unfold fld
  cases Nat.decLt l lo with
  | isTrue g => exact absurd g (Nat.not_lt_of_le h1)
  | isFalse _ =>
    cases Nat.decLt l hi with
    | isTrue _ => rfl
    | isFalse g => exact absurd h2 g

/-! ## the slice -/

section
variable (q m : Nat)

/-- the number of the links -/
def nl : Nat := m + m + 3 + m
/-- the number of the coordinates -/
def nc : Nat := 3 * nl m + 3 * nl m + 3 * m
/-- the links at the first time -/
def Yc (l : Nat) : (Nat → Q) → H4 Q := fld (m + 3) (nl m) 0 l
/-- the links at the second time -/
def Yd (l : Nat) : (Nat → Q) → H4 Q := fld (m + 3) (nl m) (3 * nl m) l
/-- the gauge transformation -/
def Kc (i : Nat) : (Nat → Q) → H4 Q := fld 0 m (3 * nl m + 3 * nl m) i

variable (hV : (cu (q + 1)).1 * (cu (q + 1)).2.1 * (cu (q + 1)).2.2 = m + 1) (pp : Q) (p0 : ratO.le ratR.zero pp)
  (hs : ratO.le (db (db (db (db (db (ratR.mul (sq2 q) pp)))))) ratR.one) (B B' : Nat → H4 Q) (uB : ∀ l, qn ratR (B l) = ratR.one) (uB' : ∀ l, qn ratR (B' l) = ratR.one)
  (hp : ∀ p, p ∈ Pb (cu (q + 1)) m → ratO.le (nr ratR (plq ratR B p).v) pp) (hp' : ∀ p, p ∈ Pb (cu (q + 1)) m → ratO.le (nr ratR (plq ratR B' p).v) pp)
  (γ : Q) (γ0 : ratO.le ratR.zero γ) (hγ : ratO.le (ratR.mul γ (Mg q m)) ratR.one)

/-- the list of the slice -/
def Fc : List ((Nat → Q) → H4 Q) := Fs (sL (cu (q + 1)) m) (tL (cu (q + 1)) m) B B' (Yc m) (Yd m) (Kc m) (Lb (cu (q + 1)) m) (Pb (cu (q + 1)) m)
/-- the size of the coordinates -/
def Nc (w : Nat → Q) : Q := Nm q m (Yc m) (Yd m) (Kc m) w

include hV p0 hs uB uB' hp hp' γ0 hγ in
/-- **the gap in the coordinates** -/
theorem gapc (w : Nat → Q) : ratO.le (ratR.mul γ (Nc q m w)) (Q0 (Fc q m B B') w) :=
  FormGap.gap q m hV pp p0 hs B B' uB uB' (Yc m) (Yd m) (Kc m) hp hp' (fun l => fld_0 _ _ _ l) (fun l => fld_0 _ _ _ l) (fun i => fld_0 _ _ _ i) w
    (fun l h => fld_lo _ _ _ l (Nat.lt_of_lt_of_le h (Nat.le_add_right m 3)) w) (fun μ h => fld_lo _ _ _ (m + μ) (Nat.add_lt_add_left h m) w)
    (fun l h => fld_lo _ _ _ l (Nat.lt_of_lt_of_le h (Nat.le_add_right m 3)) w) (fun μ h => fld_lo _ _ _ (m + μ) (Nat.add_lt_add_left h m) w)
    (fld_hi _ _ _ m (Nat.le_refl m) w) γ γ0 hγ

include hV p0 hs uB uB' hp hp' γ0 hγ in
/-- **the form with its centre** -/
theorem centre : ∃ (c : Nat → Q) (r : Q), ratO.le ratR.zero r ∧ ratO.le r (sm ratR (fun f => qn ratR (f z0)) (Fc q m B B')) ∧
    ratO.le (ratR.mul γ (Nc q m c)) (sm ratR (fun f => qn ratR (f z0)) (Fc q m B B')) ∧
    ∀ w, ratR.add (sm ratR (fun l => qn ratR (gt ratR (Kc m (sL (cu (q + 1)) m l) w) (Yd m l w) (Kc m (tL (cu (q + 1)) m l) w) (B' l) (Yc m l w) (B l))) (Lb (cu (q + 1)) m))
      (ratR.add (sm ratR (cub ratR B (rd ratR B (fun l => Yc m l w))) (Pb (cu (q + 1)) m)) (sm ratR (cub ratR B' (rd ratR B' (fun l => Yd m l w))) (Pb (cu (q + 1)) m))) =
      ratR.add (Q0 (Fc q m B B') (ln w ratR.one c)) r :=
  BoxAff.box (nc m) (sL (cu (q + 1)) m) (tL (cu (q + 1)) m) B B' (Yc m) (Yd m) (Kc m) (Lb (cu (q + 1)) m) (Pb (cu (q + 1)) m)
    (ah_fld _ _ _ _ (Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))
    (ah_fld _ _ _ _ (Nat.le_add_right _ _)) (ah_fld _ _ _ _ (Nat.le_refl _)) γ (Nc q m)
    (gapc q m hV pp p0 hs B B' uB uB' hp hp' γ γ0 hγ)
end

end FormCo
#print axioms FormCo.idx
#print axioms FormCo.ah_blk
#print axioms FormCo.ah_fld
#print axioms FormCo.fld_0
#print axioms FormCo.fld_lo
#print axioms FormCo.fld_hi
#print axioms FormCo.fld_in
#print axioms FormCo.gapc
#print axioms FormCo.centre
