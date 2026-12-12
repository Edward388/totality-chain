/-
  ym/TMChain — T45, B1q middle range, Taylor-model route step 4: the Migdal step on lists of Taylor models.

  Mirrors of the exact maps, with soundness (RepL: entrywise models):
    dotN / dotT / cgcT / cgPT     Clebsch–Gordan products                (dotN_sound, dotT_sound, cgcT_sound, cgPT_sound)
    pw4T, pw3T, decMT             fourth powers and 1/(n+1)³ decimation  (decMT_sound)
    WmT                           the degree-16 map of ProjMK            (WmT_sound)
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.TMOpsZ

namespace TMChain

open YMChain SU2Char Signed TMZ TMOpsZ MigdalCone LinkIntegral

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

def RepL (S : Nat) (u : R) : List R → List TM → Prop
  | [], [] => True
  | [], _ :: _ => False
  | _ :: _, [] => False
  | x :: xs, T :: Ts => Rep K O S u x T.1 T.2 ∧ RepL S u xs Ts

def zT : TM := ([], 0)

theorem zT_sound (S : Nat) (u : R) : Rep K O S u K.zero zT.1 zT.2 := by
  show AbsLe K O K.zero (K.add (K.mul (cN K S) K.zero) (K.neg K.zero))
  exact ⟨nn_eq K O _ _ (by lib_ring) (O.le_refl K.zero), nn_eq K O _ _ (by lib_ring) (O.le_refl K.zero)⟩

def oneT (S : Nat) : TM := ([(S, 0)], 0)

theorem oneT_sound (S : Nat) (u : R) : Rep K O S u K.one (oneT S).1 (oneT S).2 := by
  show AbsLe K O K.zero (K.add (K.mul (cN K S) K.one) (K.neg (K.add (K.add (cN K S) (K.neg K.zero)) (K.mul u K.zero))))
  exact ⟨nn_eq K O _ _ (by lib_ring) (O.le_refl K.zero), nn_eq K O _ _ (by lib_ring) (O.le_refl K.zero)⟩

variable (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)

/-! ### dot products -/

def dotN (g : Nat → Nat) : Nat → List TM → TM
  | _, [] => zT
  | m, B :: Bs => addT (scaleN (g m) B) (dotN g (m + 1) Bs)

include h1 in
theorem dotN_sound (S : Nat) (u : R) (g : Nat → Nat) : ∀ (m : Nat) (b : List R) (Bs : List TM), RepL K O S u b Bs →
    Rep K O S u (dot K m b (fun k => cN K (g k))) (dotN g m Bs).1 (dotN g m Bs).2
  | _, [], [], _ => zT_sound K O S u
  | _, [], _ :: _, h => False.elim h
  | _, _ :: _, [], h => False.elim h
  | m, c :: b, B :: Bs, h => by
    have s := scaleN_sound K O h1 S u c (g m) B h.1
    rw [K.mul_comm] at s
    exact addT_sound K O S u _ _ _ _ s (dotN_sound S u g (m + 1) b Bs h.2)

def dotT (S D : Nat) (fT : Nat → TM) : Nat → List TM → Bool × TM
  | _, [] => (true, zT)
  | m, A :: As => ((mulT S D A (fT m)).1 && (dotT S D fT (m + 1) As).1, addT (mulT S D A (fT m)).2 (dotT S D fT (m + 1) As).2)

include h1 h10 in
theorem dotT_sound (S D : Nat) (hS : 1 ≤ S) (u : R) (hu : AbsLe K O K.one u) (f : Nat → R) (fT : Nat → TM)
    (hf : ∀ j, Rep K O S u (f j) (fT j).1 (fT j).2) :
    ∀ (m : Nat) (a : List R) (As : List TM), RepL K O S u a As → (dotT S D fT m As).1 = true →
    Rep K O S u (dot K m a f) (dotT S D fT m As).2.1 (dotT S D fT m As).2.2
  | _, [], [], _, _ => zT_sound K O S u
  | _, [], _ :: _, h, _ => False.elim h
  | _, _ :: _, [], h, _ => False.elim h
  | m, c :: a, A :: As, h, hc => by
    have ⟨c1, c2⟩ := band _ _ hc
    exact addT_sound K O S u _ _ _ _ (mulT_sound K O h1 h10 S D hS u c (f m) hu A (fT m) h.1 (hf m) c1)
      (dotT_sound S D hS u hu f fT hf (m + 1) a As h.2 c2)

def cgcT (S D : Nat) (As Bs : List TM) (n : Nat) : Bool × TM :=
  dotT S D (fun j => dotN (fun k => Fusion.cg j k n) 0 Bs) 0 As

include h1 h10 in
theorem cgcT_sound (S D : Nat) (hS : 1 ≤ S) (u : R) (hu : AbsLe K O K.one u) (a b : List R) (As Bs : List TM)
    (ha : RepL K O S u a As) (hb : RepL K O S u b Bs) (n : Nat) (hc : (cgcT S D As Bs n).1 = true) :
    Rep K O S u (cgc K a b n) (cgcT S D As Bs n).2.1 (cgcT S D As Bs n).2.2 :=
  dotT_sound K O h1 h10 S D hS u hu _ _ (fun j => dotN_sound K O h1 S u _ 0 b Bs hb) 0 a As ha hc

def lmapB (fT : Nat → Bool × TM) : Nat → Nat → Bool × List TM
  | _, 0 => (true, [])
  | m, L + 1 => ((fT m).1 && (lmapB fT (m + 1) L).1, (fT m).2 :: (lmapB fT (m + 1) L).2)

theorem lmapB_sound (S : Nat) (u : R) (f : Nat → R) (fT : Nat → Bool × TM)
    (hf : ∀ n, (fT n).1 = true → Rep K O S u (f n) (fT n).2.1 (fT n).2.2) :
    ∀ m L, (lmapB fT m L).1 = true → RepL K O S u (lmap f m L) (lmapB fT m L).2
  | _, 0, _ => trivial
  | m, L + 1, hc => by
    have ⟨c1, c2⟩ := band _ _ hc
    exact ⟨hf m c1, lmapB_sound S u f fT hf (m + 1) L c2⟩

def cgPT (S D : Nat) (As Bs : List TM) (L : Nat) : Bool × List TM := lmapB (fun n => cgcT S D As Bs n) 0 L

include h1 h10 in
theorem cgPT_sound (S D : Nat) (hS : 1 ≤ S) (u : R) (hu : AbsLe K O K.one u) (a b : List R) (As Bs : List TM)
    (ha : RepL K O S u a As) (hb : RepL K O S u b Bs) (L : Nat) (hc : (cgPT S D As Bs L).1 = true) :
    RepL K O S u (ProjMK.cgP K a b L) (cgPT S D As Bs L).2 :=
  lmapB_sound K O S u _ _ (fun n hn => cgcT_sound K O h1 h10 S D hS u hu a b As Bs ha hb n hn) 0 L hc

/-! ### powers and decimation -/

def pwT (S D : Nat) (x : TM) : Nat → Bool × TM
  | 0 => (true, oneT S)
  | k + 1 => ((pwT S D x k).1 && (mulT S D (pwT S D x k).2 x).1, (mulT S D (pwT S D x k).2 x).2)

include h1 h10 in
theorem pwT_sound (S D : Nat) (hS : 1 ≤ S) (u a : R) (hu : AbsLe K O K.one u) (x : TM) (hx : Rep K O S u a x.1 x.2) :
    ∀ k, (pwT S D x k).1 = true → Rep K O S u (pwR K a k) (pwT S D x k).2.1 (pwT S D x k).2.2
  | 0, _ => oneT_sound K O S u
  | k + 1, hc => by
    have ⟨c1, c2⟩ := band _ _ hc
    exact mulT_sound K O h1 h10 S D hS u _ a hu _ x (pwT_sound S D hS u a hu x hx k c1) hx c2

def decMT (S D : Nat) : Nat → List TM → Bool × List TM
  | _, [] => (true, [])
  | m, A :: As =>
    ((pwT S D A 4).1 && (invChk S (m + 1) (S / (m + 1)) && ((pwT S D (invT (S / (m + 1))) 3).1
      && ((mulT S D (pwT S D A 4).2 (pwT S D (invT (S / (m + 1))) 3).2).1 && (decMT S D (m + 1) As).1))),
     (mulT S D (pwT S D A 4).2 (pwT S D (invT (S / (m + 1))) 3).2).2 :: (decMT S D (m + 1) As).2)

include h1 h10 in
theorem decMT_sound (S D : Nat) (hS : 1 ≤ S) (u : R) (hu : AbsLe K O K.one u) :
    ∀ (m : Nat) (a : List R) (As : List TM), RepL K O S u a As → (decMT S D m As).1 = true →
    RepL K O S u (decM K O F m a) (decMT S D m As).2
  | _, [], [], _, _ => trivial
  | _, [], _ :: _, h, _ => False.elim h
  | _, _ :: _, [], h, _ => False.elim h
  | m, c :: a, A :: As, h, hc => by
    have ⟨c1, r1⟩ := band _ _ hc
    have ⟨c2, r2⟩ := band _ _ r1
    have ⟨c3, r3⟩ := band _ _ r2
    have ⟨c4, c5⟩ := band _ _ r3
    have p4 := pwT_sound K O h1 h10 S D hS u c hu A h.1 4 c1
    have iv := invT_sound K O F h1 h10 S (m + 1) (S / (m + 1)) u c2
    have p3 := pwT_sound K O h1 h10 S D hS u _ hu _ iv 3 c3
    exact ⟨mulT_sound K O h1 h10 S D hS u _ _ hu _ _ p4 p3 c4, decMT_sound S D hS u hu (m + 1) a As h.2 c5⟩

/-! ### the degree-16 map -/

def WmT (S D L : Nat) (Vs : List TM) : Bool × List TM :=
  ((cgPT S D Vs Vs (L + 1)).1 && ((cgPT S D (cgPT S D Vs Vs (L + 1)).2 (cgPT S D Vs Vs (L + 1)).2 (L + 1)).1
    && (decMT S D 0 (cgPT S D (cgPT S D Vs Vs (L + 1)).2 (cgPT S D Vs Vs (L + 1)).2 (L + 1)).2).1),
   (decMT S D 0 (cgPT S D (cgPT S D Vs Vs (L + 1)).2 (cgPT S D Vs Vs (L + 1)).2 (L + 1)).2).2)

include h1 h10 in
theorem WmT_sound (S D L : Nat) (hS : 1 ≤ S) (u : R) (hu : AbsLe K O K.one u) (v : List R) (Vs : List TM)
    (hv : RepL K O S u v Vs) (hc : (WmT S D L Vs).1 = true) : RepL K O S u (ProjMK.Wm K O F L v) (WmT S D L Vs).2 := by
  have ⟨c1, r1⟩ := band _ _ hc
  have ⟨c2, c3⟩ := band _ _ r1
  have P := cgPT_sound K O h1 h10 S D hS u hu v v Vs Vs hv hv (L + 1) c1
  have Q := cgPT_sound K O h1 h10 S D hS u hu _ _ _ _ P P (L + 1) c2
  exact decMT_sound K O F h1 h10 S D hS u hu 0 _ _ Q c3

end TMChain

#print axioms TMChain.WmT_sound
