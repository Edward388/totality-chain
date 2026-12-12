/-
  T333 piece Mot95. found/Mot95 -- total degree and the top coefficient after linear substitution:
  if f in k variables has total degree at most D (TdLe), then f(b + c x) has degree at most D in x
  and its coefficient at x^D is Etop c f D, which does not depend on b (sub_top).

  TdLe at level k + 1 asks the coefficient of x^i to have total degree at most D - i, and to be 0
  for i > D (TdL). Etop sums the top coefficients of the pieces times powers of c (EsumL). The proof
  is one Horner step at a time (Mot94 lin_step) over the coefficient list (horner_top).
    * TdL, TdLe, EsumL, Etop; horner_zero, horner_top, sub_zero, sub_top.
  Written with ASCII forms only. CIC dependence: definitional proof irrelevance (through Mot60).
-/
import found.Mot94

namespace Found.Mot95

open DetChain (CRing add_zero' mul_zero)
open Found.Mot1 (Fld)
open Found.Mot57 (coef Ext ext_refl ext_trans)
open Found.Mot58 (addR mulR coef_add mul_congr_r)
open Found.Mot59 (mul_nil_r)
open Found.Mot88 (tow)
open Found.Mot93 (DegLe deg_add)
open Found.Mot94 (hornerL hd0 tl0 subL lin_step)

/-- Degree bounds along a coefficient list: entry i within D - i, entries beyond D zero. -/
def TdL {T : Type} (Zp : T -> Prop) (P : T -> Nat -> Prop) : List T -> Nat -> Prop
  | [], _ => True
  | u :: us, 0 => P u 0 /\ forall v, v ∈ us -> Zp v
  | u :: us, D + 1 => P u (D + 1) /\ TdL Zp P us D

section
variable {R : Type} (F : Fld R)

/-- Total degree at most D. -/
def TdLe : (k : Nat) -> (tow F k).T -> Nat -> Prop
  | 0, _, _ => True
  | k + 1, p, D => TdL (fun v => v = (tow F k).K.zero) (TdLe k) p.1 D

def EsumL {T : Type} (g : T -> Nat -> R) (c0 : R) : List T -> Nat -> R
  | [], _ => F.zero
  | u :: _, 0 => g u 0
  | u :: us, D + 1 => F.add (g u (D + 1)) (F.mul c0 (EsumL g c0 us D))

/-- The coefficient of x^D after y -> b + c x (independent of b). -/
def Etop : (k : Nat) -> List R -> (tow F k).T -> Nat -> R
  | 0, _, a, 0 => a
  | 0, _, _, _ + 1 => F.zero
  | k + 1, c, p, D => EsumL F (Etop k (tl0 c)) (hd0 F.toCRing c) p.1 D

theorem horner_zero (beta : List R) : forall us : List (List R), (forall v, v ∈ us -> Ext F.toCRing v []) ->
    Ext F.toCRing (hornerL F.toCRing beta us) []
  | [], _ => ext_refl F.toCRing []
  | u :: us, h => fun i => by
    show coef F.toCRing (addR F.toCRing u (mulR F.toCRing beta (hornerL F.toCRing beta us))) i = F.zero
    rw [coef_add, h u (List.Mem.head _) i,
      ext_trans F.toCRing _ _ _ (mul_congr_r F.toCRing _ _ (horner_zero beta us (fun v hv => h v (List.Mem.tail _ hv))) beta)
        (mul_nil_r F.toCRing beta) i]
    exact F.zero_add _

theorem map_mem {A B : Type} (g : A -> B) (P : B -> Prop) (Q : A -> Prop) (hq : forall a, Q a -> P (g a)) :
    forall l : List A, (forall a, a ∈ l -> Q a) -> forall b, b ∈ l.map g -> P b
  | [], _, _, hb => nomatch hb
  | a :: l, h, b, hb => by
    cases hb with
    | head => exact hq a (h a (List.Mem.head _))
    | tail _ h' => exact map_mem g P Q hq l (fun a' ha => h a' (List.Mem.tail _ ha)) b h'

/-- Horner along a list with degree bounds: bound D, top coefficient EsumL. -/
theorem horner_top {T : Type} (Zp : T -> Prop) (P : T -> Nat -> Prop) (sub : T -> List R) (g : T -> Nat -> R)
    (hz : forall v, Zp v -> Ext F.toCRing (sub v) [])
    (hP : forall u D, P u D -> DegLe F.toCRing (sub u) D /\ coef F.toCRing (sub u) D = g u D) (b0 c0 : R) :
    forall (us : List T) (D : Nat), TdL Zp P us D ->
      DegLe F.toCRing (hornerL F.toCRing [b0, c0] (us.map sub)) D /\
        coef F.toCRing (hornerL F.toCRing [b0, c0] (us.map sub)) D = EsumL F g c0 us D
  | [], _, _ => ⟨fun _ _ => rfl, rfl⟩
  | u :: us, 0, h => by
    have h0 : Ext F.toCRing (mulR F.toCRing [b0, c0] (hornerL F.toCRing [b0, c0] (us.map sub))) [] :=
      ext_trans F.toCRing _ _ _
        (mul_congr_r F.toCRing _ _ (horner_zero F _ _ (map_mem sub _ Zp hz us h.2)) _) (mul_nil_r F.toCRing _)
    have ⟨d1, t1⟩ := hP u 0 h.1
    refine ⟨deg_add F.toCRing _ _ 0 d1 (fun j _ => h0 j), ?_⟩
    show coef F.toCRing (addR F.toCRing (sub u) (mulR F.toCRing [b0, c0] (hornerL F.toCRing [b0, c0] (us.map sub)))) 0 = g u 0
    rw [coef_add, h0 0, t1]
    exact add_zero' F.toCRing _
  | u :: us, D + 1, h => by
    have ⟨ih1, ih2⟩ := horner_top Zp P sub g hz hP b0 c0 us D h.2
    have ⟨s1, s2⟩ := lin_step F.toCRing b0 c0 _ D ih1
    have ⟨d1, t1⟩ := hP u (D + 1) h.1
    refine ⟨deg_add F.toCRing _ _ (D + 1) d1 s1, ?_⟩
    show coef F.toCRing (addR F.toCRing (sub u) (mulR F.toCRing [b0, c0] (hornerL F.toCRing [b0, c0] (us.map sub)))) (D + 1) =
      F.add (g u (D + 1)) (F.mul c0 (EsumL F g c0 us D))
    rw [coef_add, t1, s2, ih2]

theorem sub_zero : forall (k : Nat) (b c : List R), Ext F.toCRing (subL F k b c (tow F k).K.zero) []
  | 0, _, _ => fun i => by cases i <;> rfl
  | _ + 1, _, _ => ext_refl F.toCRing []

/-- Linear substitution: degree at most D, top coefficient Etop (independent of b). -/
theorem sub_top : forall (k : Nat) (b c : List R) (p : (tow F k).T) (D : Nat), TdLe F k p D ->
    DegLe F.toCRing (subL F k b c p) D /\ coef F.toCRing (subL F k b c p) D = Etop F k c p D
  | 0, _, _, a, D, _ => by
    refine ⟨fun j hj => ?_, ?_⟩
    · cases j with
      | zero => exact absurd hj (Nat.not_lt_zero _)
      | succ _ => rfl
    · cases D <;> rfl
  | k + 1, b, c, p, D, h =>
    horner_top F (fun v => v = (tow F k).K.zero) (TdLe F k) (subL F k (tl0 b) (tl0 c))
      (Etop F k (tl0 c))
      (fun v hv => by rw [hv]; exact sub_zero F k _ _)
      (fun u D' hu => sub_top k _ _ u D' hu) (hd0 F.toCRing b) (hd0 F.toCRing c) p.1 D h

end

end Found.Mot95

#print axioms Found.Mot95.horner_zero
#print axioms Found.Mot95.map_mem
#print axioms Found.Mot95.horner_top
#print axioms Found.Mot95.sub_zero
#print axioms Found.Mot95.sub_top
