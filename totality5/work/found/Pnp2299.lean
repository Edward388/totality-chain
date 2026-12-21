/-
  T330 piece 2299. found/Pnp2299 -- the quasi-polynomial frame with descriptions of a fixed length (M5 route (b),
  step 3: room for the fast check).

  A fast check runs within time A of |x| + |d|, so short descriptions leave it no time. The frame is restated with a
  length filter: the check decides (|d| = L |x| and d describes a witness) for a length function L below qpC c a
  (FastCheckQL), and easy witnesses come with descriptions of length exactly L |x| (EasyWitQL); together they still
  contradict nqp_hierarchy (frameQL), because short descriptions are simply rejected. For ACC0 descriptions the code
  encA f r reads f and ignores the tail r (encA_app, exA_encR), so a formula whose code fits in L |x| is padded to a
  description of length exactly L |x| (easyql_of_acc), and ew_accQL is the ACC0 frame with this filter.
    * unA_app, encA_app, encAL_app, len_pad, exA_encR;
    * FastCheckQL, EasyWitQL, frameQL, EasyAccQL, easyql_of_acc, frame_accQL, ew_accQL.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2297

namespace Found.Pnp2299

set_option autoImplicit false

open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf4 (DecRM)
open Found.Pnp815 (AF AFL)
open Found.Pnp760 (unA)
open Found.Pnp821 (encA encAL mz dec_enc)
open Found.Pnp824 (evD ExA tabA)
open Found.Pnp827 (InAcc)
open Found.Pnp2292 (qpC)
open Found.Pnp2296 (InNQPw Ldq nqp_hierarchy)
open Found.Pnp2297 (WitQ witq_ld)

theorem unA_app : forall (i : Nat) (r : List Bool), unA i r = unA i [] ++ r
  | 0, _ => rfl
  | i + 1, r => by
    show true :: unA i r = true :: (unA i [] ++ r)
    rw [unA_app i r]

mutual
theorem encA_app : (f : AF) -> (r : List Bool) -> encA f r = encA f [] ++ r
  | .var i, r => by
    show false :: false :: unA i r = false :: false :: (unA i [] ++ r)
    rw [unA_app i r]
  | .neg f, r => by
    show false :: true :: encA f r = false :: true :: (encA f [] ++ r)
    rw [encA_app f r]
  | .andG l, r => by
    show true :: false :: false :: encAL l r = true :: false :: false :: (encAL l [] ++ r)
    rw [encAL_app l r]
  | .orG l, r => by
    show true :: false :: true :: encAL l r = true :: false :: true :: (encAL l [] ++ r)
    rw [encAL_app l r]
  | .modG m l, r => by
    show true :: true :: unA m (encAL l r) = true :: true :: (unA m (encAL l []) ++ r)
    rw [encAL_app l r, unA_app m (encAL l [] ++ r), unA_app m (encAL l []), Found.Owf140.app_assoc']
theorem encAL_app : (l : AFL) -> (r : List Bool) -> encAL l r = encAL l [] ++ r
  | .nil, _ => rfl
  | .cons f l, r => by
    show true :: encA f (encAL l r) = true :: (encA f (encAL l []) ++ r)
    rw [encAL_app l r, encA_app f (encAL l [] ++ r), encA_app f (encAL l []), Found.Owf140.app_assoc']
end

theorem len_pad (f : AF) (k : Nat) : (encA f (tr k)).length = (encA f []).length + k := by
  rw [encA_app f (tr k), Found.Owf140.lenB_app, Found.Owf147.tr_len]

theorem exA_encR (m F : Nat -> Nat) (x : List Bool) (f : AF) (r : List Bool) (hF : mz f < F x.length) :
    ExA m F x (encA f r) = tabA (m x.length) f :=
  Found.Pnp806.map_congr' _ _ (fun y => by
    show evD (F x.length) y (encA f r) = _
    unfold evD
    rw [dec_enc f (F x.length) r hF]) _

section
variable (A : PE) (c a : Nat) (L : Nat -> Nat)

def FastCheckQL (Ex : List Bool -> List Bool -> List Bool) : Prop :=
  Exists fun V : List Ins => Exists fun e : PE => Exists fun V' : List Bool -> Bool =>
    (forall n, pe e n <= pe A n) /\ DecRM V e V' /\
    forall x d, V' (enc x d) = true <-> (d.length = L x.length /\ WitQ A c a x (Ex x d))

def EasyWitQL (Ex : List Bool -> List Bool -> List Bool) : Prop :=
  (forall n, L n <= qpC c a n) /\
  forall x, Ldq A c a x = true -> Exists fun d : List Bool => d.length = L x.length /\ WitQ A c a x (Ex x d)

theorem frameQL (Ex : List Bool -> List Bool -> List Bool) (hE : EasyWitQL A c a L Ex)
    (hF : FastCheckQL A c a L Ex) : False :=
  match hF with
  | Exists.intro V (Exists.intro e (Exists.intro V' hV)) =>
    (nqp_hierarchy A c a).2 V e V' hV.1 hV.2.1 (fun x => Iff.intro
      (fun h => match hE.2 x h with
        | Exists.intro d hd => Exists.intro d (And.intro (by rw [hd.1]; exact hE.1 x.length)
            ((hV.2.2 x d).2 hd)))
      (fun h => match h with
        | Exists.intro d hd => witq_ld A c a x (Ex x d) ((hV.2.2 x d).1 hd.2).2))

def EasyAccQL (m F : Nat -> Nat) : Prop :=
  (forall n, L n <= qpC c a n) /\
  forall x, Ldq A c a x = true -> Exists fun f : AF =>
    mz f < F x.length /\ (encA f []).length <= L x.length /\ WitQ A c a x (tabA (m x.length) f)

theorem easyql_of_acc (m F : Nat -> Nat) (h : EasyAccQL A c a L m F) : EasyWitQL A c a L (ExA m F) :=
  And.intro h.1 (fun x hx => match h.2 x hx with
    | ⟨f, hF, hl, hw⟩ => match Found.Pnp85.le_dest hl with
      | ⟨k, hk⟩ => ⟨encA f (tr k), by rw [len_pad]; exact hk, by rw [exA_encR m F x f (tr k) hF]; exact hw⟩)

theorem frame_accQL (m F : Nat -> Nat) (hE : EasyAccQL A c a L m F) (hF : FastCheckQL A c a L (ExA m F)) : False :=
  frameQL A c a L (ExA m F) (easyql_of_acc A c a L m F hE) hF

/-- The ACC0 frame at quasi-polynomial certificate length with descriptions of length exactly L. -/
theorem ew_accQL (Ok : (Nat -> Nat) -> (Nat -> Nat) -> Prop)
    (EW : (forall L', InNQPw L' -> InAcc L') -> Exists fun m => Exists fun F => Ok m F /\ EasyAccQL A c a L m F)
    (SAT : forall m F, Ok m F -> FastCheckQL A c a L (ExA m F)) :
    Not (forall L', InNQPw L' -> InAcc L') :=
  fun hall => match EW hall with
    | ⟨m, F, hok, he⟩ => frame_accQL A c a L m F he (SAT m F hok)

end

end Found.Pnp2299
#print axioms Found.Pnp2299.unA_app
#print axioms Found.Pnp2299.encA_app
#print axioms Found.Pnp2299.encAL_app
#print axioms Found.Pnp2299.len_pad
#print axioms Found.Pnp2299.exA_encR
#print axioms Found.Pnp2299.FastCheckQL
#print axioms Found.Pnp2299.EasyWitQL
#print axioms Found.Pnp2299.frameQL
#print axioms Found.Pnp2299.EasyAccQL
#print axioms Found.Pnp2299.easyql_of_acc
#print axioms Found.Pnp2299.frame_accQL
#print axioms Found.Pnp2299.ew_accQL
