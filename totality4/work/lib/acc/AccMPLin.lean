/-
  lib/acc/AccMPLin.lean — T46 shared library, P vs NP cell 4 (A3-EW), PCP soundness algebra (P3c, step c2a):
  linear operations on polynomials in several variables (MP of AccMultiLine). addM adds two polynomials, smulM
  multiplies by a constant, liftC L P is the polynomial L(x0) · P(x1, …) in one more variable, sumLift adds the lifts
  of a list. Values: evM_addM, evM_smulM, evM_liftC, evM_sumLift. Degrees: addM and smulM keep DegLe d; the lift of
  a univariate L with at most d+1 coefficients and of P with DegLe d has DegLe d; so does a sum of such lifts.
    addL, addM, smulM, liftC, sumLift, evH_addL, evH_mapL, evH_scale, evM_addM, evM_smulM, sumR, evM_liftC, evM_sumLift,
    len_addL, allD_addL, allD_map, len_map'', deg_addM, deg_smulM, deg_liftC, deg_sumLift
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFFInterp

namespace LibAccMPLin
open DetChain LibRing LibPoly LibAccMultiLine

variable {R : Type} (K : CRing R)

/-- Add two lists entrywise with f, keeping the longer tail. -/
def addL {X : Type} (f : X → X → X) : List X → List X → List X
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => f a b :: addL f p q

def addM : (k : Nat) → MP R k → MP R k → MP R k
  | 0, a, b => K.add a b
  | k + 1, p, q => addL (addM k) p q

def smulM (c : R) : (k : Nat) → MP R k → MP R k
  | 0, a => K.mul c a
  | k + 1, p => List.map (smulM c k) (show List (MP R k) from p)

/-- L(x0) · P(rest) as a polynomial in one more variable. -/
def liftC (k : Nat) (L : List R) (P : MP R k) : MP R (k + 1) := L.map (fun l => smulM K l k P)

def sumLift (k : Nat) : List (List R × MP R k) → MP R (k + 1)
  | [] => ([] : List (MP R k))
  | lp :: lps => addM K (k + 1) (liftC K k lp.1 lp.2) (sumLift k lps)

theorem evH_addL {X : Type} (f : X → X → X) (g : X → R) (hf : ∀ a b, g (f a b) = K.add (g a) (g b)) (x0 : R) :
    ∀ p q : List X, evH K g x0 (addL f p q) = K.add (evH K g x0 p) (evH K g x0 q)
  | [], q => by show evH K g x0 q = K.add K.zero _; lib_ring
  | a :: p, [] => by
    show evH K g x0 (a :: p) = K.add (evH K g x0 (a :: p)) K.zero
    generalize evH K g x0 (a :: p) = v; lib_ring
  | a :: p, b :: q => by
    show K.add (g (f a b)) (K.mul x0 (evH K g x0 (addL f p q))) =
      K.add (K.add (g a) (K.mul x0 (evH K g x0 p))) (K.add (g b) (K.mul x0 (evH K g x0 q)))
    rw [hf a b, evH_addL f g hf x0 p q]
    lib_ring

theorem evH_mapL {X Y : Type} (h : X → Y) (g : Y → R) (x0 : R) :
    ∀ l : List X, evH K g x0 (l.map h) = evH K (fun c => g (h c)) x0 l
  | [] => rfl
  | a :: l => by
    show K.add (g (h a)) (K.mul x0 (evH K g x0 (l.map h))) = K.add (g (h a)) (K.mul x0 (evH K (fun c => g (h c)) x0 l))
    rw [evH_mapL h g x0 l]

theorem evH_scale {X : Type} (g g' : X → R) (s x0 : R) (hg : ∀ c, g' c = K.mul s (g c)) :
    ∀ l : List X, evH K g' x0 l = K.mul s (evH K g x0 l)
  | [] => by show K.zero = K.mul s K.zero; lib_ring
  | a :: l => by
    show K.add (g' a) (K.mul x0 (evH K g' x0 l)) = K.mul s (K.add (g a) (K.mul x0 (evH K g x0 l)))
    rw [hg a, evH_scale g g' s x0 hg l]
    lib_ring

theorem evM_addM : ∀ (k : Nat) (P Q : MP R k) (x : List R), evM K k (addM K k P Q) x = K.add (evM K k P x) (evM K k Q x)
  | 0, _, _, _ => rfl
  | k + 1, P, Q, x => evH_addL K (addM K k) (fun c => evM K k c x.tail) (fun a b => evM_addM k a b x.tail) _ P Q

theorem evM_smulM (c : R) : ∀ (k : Nat) (P : MP R k) (x : List R), evM K k (smulM K c k P) x = K.mul c (evM K k P x)
  | 0, _, _ => rfl
  | k + 1, P, x => by
    show evH K (fun c => evM K k c x.tail) (x.headD K.zero) (List.map (smulM K c k) (show List (MP R k) from P)) =
      K.mul c (evH K (fun c => evM K k c x.tail) (x.headD K.zero) P)
    rw [evH_mapL]
    exact evH_scale K _ _ c _ (fun a => evM_smulM c k a x.tail) _

/-- **Value of a lift: L(x0) · P(rest).** -/
theorem evM_liftC (k : Nat) (L : List R) (P : MP R k) (a : R) (xr : List R) :
    evM K (k + 1) (liftC K k L P) (a :: xr) = K.mul (ev K L a) (evM K k P xr) := by
  show evH K (fun c => evM K k c xr) a (L.map (fun l => smulM K l k P)) = _
  rw [evH_mapL]
  have h : ∀ l : List R, evH K (fun c => evM K k (smulM K c k P) xr) a l = K.mul (ev K l a) (evM K k P xr) := by
    intro l
    induction l with
    | nil => show K.zero = K.mul K.zero _; lib_ring
    | cons c l ih =>
      show K.add (evM K k (smulM K c k P) xr) (K.mul a (evH K (fun c => evM K k (smulM K c k P) xr) a l)) =
        K.mul (K.add c (K.mul a (ev K l a))) (evM K k P xr)
      rw [ih, evM_smulM]
      lib_ring
  exact h L

/-- The value of a sum of lifts, written out. -/
def sumR (k : Nat) (a : R) (xr : List R) : List (List R × MP R k) → R
  | [] => K.zero
  | lp :: lps => K.add (K.mul (ev K lp.1 a) (evM K k lp.2 xr)) (sumR k a xr lps)

theorem evM_sumLift (k : Nat) (a : R) (xr : List R) : ∀ lps : List (List R × MP R k),
    evM K (k + 1) (sumLift K k lps) (a :: xr) = sumR K k a xr lps
  | [] => rfl
  | lp :: lps => by
    show evM K (k + 1) (addM K (k + 1) (liftC K k lp.1 lp.2) (sumLift K k lps)) (a :: xr) = _
    rw [evM_addM, evM_liftC, evM_sumLift k a xr lps]
    rfl

theorem len_addL {X : Type} (f : X → X → X) (n : Nat) : ∀ p q : List X, p.length ≤ n → q.length ≤ n →
    (addL f p q).length ≤ n
  | [], _, _, hq => hq
  | _ :: _, [], hp, _ => hp
  | _ :: p, _ :: q, hp, hq => by
    match n, hp, hq with
    | m + 1, hp, hq =>
      show (addL f p q).length + 1 ≤ m + 1
      exact Nat.succ_le_succ (len_addL f m p q (Nat.le_of_succ_le_succ hp) (Nat.le_of_succ_le_succ hq))

theorem allD_addL {X : Type} (P : X → Prop) (f : X → X → X) (hf : ∀ a b, P a → P b → P (f a b)) :
    ∀ p q : List X, allD P p → allD P q → allD P (addL f p q)
  | [], _, _, hq => hq
  | _ :: _, [], hp, _ => hp
  | _ :: p, _ :: q, hp, hq => ⟨hf _ _ hp.1 hq.1, allD_addL P f hf p q hp.2 hq.2⟩

theorem allD_map {X Y : Type} (P : X → Prop) (Q : Y → Prop) (h : X → Y) (hh : ∀ a, P a → Q (h a)) :
    ∀ l : List X, allD P l → allD Q (l.map h)
  | [], _ => trivial
  | _ :: l, hl => ⟨hh _ hl.1, allD_map P Q h hh l hl.2⟩

theorem len_map'' {X Y : Type} (h : X → Y) : ∀ l : List X, (l.map h).length = l.length
  | [] => rfl
  | _ :: l => congrArg (· + 1) (len_map'' h l)

theorem deg_addM (d : Nat) : ∀ (k : Nat) (P Q : MP R k), DegLe d k P → DegLe d k Q → DegLe d k (addM K k P Q)
  | 0, _, _, _, _ => trivial
  | k + 1, P, Q, hP, hQ =>
    ⟨len_addL (addM K k) (d + 1) P Q hP.1 hQ.1,
     allD_addL (DegLe d k) (addM K k) (fun a b ha hb => deg_addM d k a b ha hb) P Q hP.2 hQ.2⟩

theorem deg_smulM (d : Nat) (c : R) : ∀ (k : Nat) (P : MP R k), DegLe d k P → DegLe d k (smulM K c k P)
  | 0, _, _ => trivial
  | k + 1, P, hP => by
    show List.length (α := MP R k) (List.map (smulM K c k) (show List (MP R k) from P)) ≤ d + 1 ∧
      allD (DegLe d k) (List.map (smulM K c k) (show List (MP R k) from P))
    rw [len_map'']
    exact ⟨hP.1, allD_map (DegLe d k) (DegLe d k) (smulM K c k) (fun a ha => deg_smulM d c k a ha) _ hP.2⟩

theorem deg_liftC (d k : Nat) (L : List R) (P : MP R k) (hL : L.length ≤ d + 1) (hP : DegLe d k P) :
    DegLe d (k + 1) (liftC K k L P) := by
  show List.length (α := MP R k) (L.map (fun l => smulM K l k P)) ≤ d + 1 ∧ allD (DegLe d k) (L.map (fun l => smulM K l k P))
  rw [len_map'']
  exact ⟨hL, allD_map (fun _ => True) (DegLe d k) _ (fun l _ => deg_smulM K d l k P hP) L
    (allT L)⟩
where
  allT : ∀ l : List R, allD (fun _ => True) l
    | [] => trivial
    | _ :: l => ⟨trivial, allT l⟩

theorem deg_sumLift (d k : Nat) : ∀ lps : List (List R × MP R k),
    allD (fun lp => lp.1.length ≤ d + 1 ∧ DegLe d k lp.2) lps → DegLe d (k + 1) (sumLift K k lps)
  | [], _ => ⟨Nat.zero_le _, trivial⟩
  | lp :: lps, h => deg_addM K d (k + 1) _ _ (deg_liftC K d k lp.1 lp.2 h.1.1 h.1.2) (deg_sumLift d k lps h.2)

end LibAccMPLin

#print axioms LibAccMPLin.evH_addL
#print axioms LibAccMPLin.evH_mapL
#print axioms LibAccMPLin.evH_scale
#print axioms LibAccMPLin.evM_addM
#print axioms LibAccMPLin.evM_smulM
#print axioms LibAccMPLin.evM_liftC
#print axioms LibAccMPLin.evM_sumLift
#print axioms LibAccMPLin.len_addL
#print axioms LibAccMPLin.allD_addL
#print axioms LibAccMPLin.allD_map
#print axioms LibAccMPLin.len_map''
#print axioms LibAccMPLin.deg_addM
#print axioms LibAccMPLin.deg_smulM
#print axioms LibAccMPLin.deg_liftC
#print axioms LibAccMPLin.deg_sumLift
