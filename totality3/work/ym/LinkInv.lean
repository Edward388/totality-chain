/-
  ym/LinkInv — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 30c-3): finite weighted sums on the unit quaternions, and on
  the configurations of n links, which are invariant under the products from the left and from the right for the functions which are
  polynomials of degree at most D in every link.
  ym/InvLoss uses the invariance for some functions only; here it is proved for this class.
    ded       equal points of a weighted list are collected, so that the weight is a function of the point
    mom_rr    the moment of the sphere does not change under ρ ↦ ρ τ
    Pd        the functions on the unit quaternions which are polynomials of degree ≤ D
    one       **for every D there are finitely many points with weights ≥ 0 of sum 1 for which the sum of every function of Pd D is invariant**
    PN        the functions of n links which are of the class Pd D in every link for fixed values at the others
    conf      **the same for n links**
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.CubSph
import ym.PolyInv
import ym.PushProd
import lib.SqrtLip

namespace LinkInv

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing Open.YangMillsC.HaarScale Open.YangMillsC.GaussRotS SphPos LeftInv
open HomPos (pt4)
open YMChain UVRec GaussSum CellLoss TwistGap SheetSum GroupMv PairCube CubeMono PolyInv SliceGp PushProd CubLink
open GaussQuat (qL qR nrm)

/-! ## collecting equal points -/

section
variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {A : Type} (dq : ∀ a b : A, Decidable (a = b))

/-- the weight w with e added at b -/
def u1 (b : A) (e : R) (w : A → R) (x : A) : R := match dq b x with
  | isTrue _ => K.add e (w x)
  | isFalse _ => w x

theorem u1_eq (b : A) (e : R) (w : A → R) (x : A) (h : b = x) : u1 K dq b e w x = K.add e (w x) := by
  unfold u1
  cases dq b x with
  | isTrue _ => rfl
  | isFalse k => exact absurd h k
theorem u1_ne (b : A) (e : R) (w : A → R) (x : A) (h : b ≠ x) : u1 K dq b e w x = w x := by
  unfold u1
  cases dq b x with
  | isTrue k => exact absurd k h
  | isFalse _ => rfl

/-- b added to a list unless it is there -/
def a1 (b : A) : List A → List A
  | [] => [b]
  | x :: l => match dq b x with
    | isTrue _ => x :: l
    | isFalse _ => x :: a1 b l

theorem a1_eq (b x : A) (l : List A) (h : b = x) : a1 dq b (x :: l) = x :: l := by
  show (match dq b x with
    | isTrue _ => x :: l
    | isFalse _ => x :: a1 dq b l) = _
  cases dq b x with
  | isTrue _ => rfl
  | isFalse k => exact absurd h k
theorem a1_ne (b x : A) (l : List A) (h : b ≠ x) : a1 dq b (x :: l) = x :: a1 dq b l := by
  show (match dq b x with
    | isTrue _ => x :: l
    | isFalse _ => x :: a1 dq b l) = _
  cases dq b x with
  | isTrue k => exact absurd k h
  | isFalse _ => rfl

def Nd : List A → Prop
  | [] => True
  | x :: l => (x ∈ l → False) ∧ Nd l

theorem a1_in (b : A) : ∀ l : List A, b ∈ a1 dq b l
  | [] => List.Mem.head _
  | x :: l => by
    cases dq b x with
    | isTrue h =>
      rw [a1_eq dq b x l h, h]
      exact List.Mem.head _
    | isFalse h =>
      rw [a1_ne dq b x l h]
      exact List.Mem.tail _ (a1_in b l)
theorem a1_up (b y : A) : ∀ l : List A, y ∈ l → y ∈ a1 dq b l
  | [], h => nomatch h
  | x :: l, h => by
    cases dq b x with
    | isTrue k =>
      rw [a1_eq dq b x l k]
      exact h
    | isFalse k =>
      rw [a1_ne dq b x l k]
      cases h with
      | head => exact List.Mem.head _
      | tail _ i => exact List.Mem.tail _ (a1_up b y l i)
theorem a1_mem (b y : A) : ∀ l : List A, y ∈ a1 dq b l → y = b ∨ y ∈ l
  | [], h => by
    cases h with
    | head => exact Or.inl rfl
    | tail _ i => exact nomatch i
  | x :: l, h => by
    cases dq b x with
    | isTrue k =>
      rw [a1_eq dq b x l k] at h
      exact Or.inr h
    | isFalse k =>
      rw [a1_ne dq b x l k] at h
      cases h with
      | head => exact Or.inr (List.Mem.head _)
      | tail _ i =>
        cases a1_mem b y l i with
        | inl p => exact Or.inl p
        | inr q => exact Or.inr (List.Mem.tail _ q)
theorem a1_nd (b : A) : ∀ l : List A, Nd l → Nd (a1 dq b l)
  | [], _ => ⟨fun h => (nomatch h), trivial⟩
  | x :: l, h => by
    cases dq b x with
    | isTrue k =>
      rw [a1_eq dq b x l k]
      exact h
    | isFalse k =>
      rw [a1_ne dq b x l k]
      refine ⟨fun i => ?_, a1_nd b l h.2⟩
      cases a1_mem dq b x l i with
      | inl p => exact k p.symm
      | inr q => exact h.1 q

theorem s_out (b : A) (e : R) (w f : A → R) : ∀ l : List A, (b ∈ l → False) → sm K (fun x => K.mul (u1 K dq b e w x) (f x)) l = sm K (fun x => K.mul (w x) (f x)) l
  | [], _ => rfl
  | x :: l, h => by
    show K.add (K.mul (u1 K dq b e w x) (f x)) (sm K (fun x => K.mul (u1 K dq b e w x) (f x)) l) = K.add (K.mul (w x) (f x)) (sm K (fun x => K.mul (w x) (f x)) l)
    rw [s_out b e w f l (fun i => h (List.Mem.tail _ i)), u1_ne K dq b e w x (fun i => h (by rw [i]; exact List.Mem.head _))]

theorem s_in (b : A) (e : R) (w f : A → R) : ∀ l : List A, Nd l → ((b ∈ l → False) → w b = K.zero) →
    sm K (fun x => K.mul (u1 K dq b e w x) (f x)) (a1 dq b l) = K.add (K.mul e (f b)) (sm K (fun x => K.mul (w x) (f x)) l)
  | [], _, h => by
    show K.add (K.mul (u1 K dq b e w b) (f b)) K.zero = K.add (K.mul e (f b)) K.zero
    rw [u1_eq K dq b e w b rfl, h (fun i => nomatch i)]
    lib_ring
  | x :: l, n, h => by
    cases dq b x with
    | isTrue k =>
      rw [a1_eq dq b x l k]
      show K.add (K.mul (u1 K dq b e w x) (f x)) (sm K (fun x => K.mul (u1 K dq b e w x) (f x)) l) = K.add (K.mul e (f b)) (K.add (K.mul (w x) (f x)) (sm K (fun x => K.mul (w x) (f x)) l))
      rw [s_out K dq b e w f l (fun i => n.1 (by rw [← k]; exact i)), u1_eq K dq b e w x k, k]
      generalize sm K (fun x => K.mul (w x) (f x)) l = s
      lib_ring
    | isFalse k =>
      rw [a1_ne dq b x l k]
      show K.add (K.mul (u1 K dq b e w x) (f x)) (sm K (fun x => K.mul (u1 K dq b e w x) (f x)) (a1 dq b l)) = K.add (K.mul e (f b)) (K.add (K.mul (w x) (f x)) (sm K (fun x => K.mul (w x) (f x)) l))
      rw [s_in b e w f l n.2 (fun i => h (fun j => by
        cases j with
        | head => exact k rfl
        | tail _ q => exact i q)), u1_ne K dq b e w x k]
      generalize sm K (fun x => K.mul (w x) (f x)) l = s
      lib_ring

/-- the points of a weighted list and the weight of a point -/
def ks : List (A × R) → List A
  | [] => []
  | p :: r => a1 dq p.1 (ks r)
def wl : List (A × R) → A → R
  | [] => fun _ => K.zero
  | p :: r => u1 K dq p.1 p.2 (wl r)

theorem ks_nd : ∀ P : List (A × R), Nd (ks dq P)
  | [] => trivial
  | p :: r => a1_nd dq p.1 _ (ks_nd r)
theorem wl_z (b : A) : ∀ P : List (A × R), (b ∈ ks dq P → False) → wl K dq P b = K.zero
  | [], _ => rfl
  | p :: r, h => by
    show u1 K dq p.1 p.2 (wl K dq r) b = K.zero
    rw [u1_ne K dq _ _ _ _ (fun e => h (by rw [← e]; exact a1_in dq p.1 _))]
    exact wl_z b r (fun i => h (a1_up dq p.1 b _ i))

/-- **the collected sum** -/
theorem ded (f : A → R) : ∀ P : List (A × R), sm K (fun p => K.mul p.2 (f p.1)) P = sm K (fun x => K.mul (wl K dq P x) (f x)) (ks dq P)
  | [] => rfl
  | p :: r => by
    show K.add (K.mul p.2 (f p.1)) (sm K (fun p => K.mul p.2 (f p.1)) r) = sm K (fun x => K.mul (u1 K dq p.1 p.2 (wl K dq r) x) (f x)) (a1 dq p.1 (ks dq r))
    rw [s_in K dq p.1 p.2 (wl K dq r) f _ (ks_nd dq r) (wl_z K dq p.1 r), ded f r]

theorem wl_nn (x : A) : ∀ P : List (A × R), (∀ p, p ∈ P → O.le K.zero p.2) → O.le K.zero (wl K dq P x)
  | [], _ => O.le_refl _
  | p :: r, h => by
    have i := wl_nn x r (fun q hq => h q (List.Mem.tail _ hq))
    show O.le K.zero (u1 K dq p.1 p.2 (wl K dq r) x)
    cases dq p.1 x with
    | isTrue k =>
      rw [u1_eq K dq _ _ _ _ k]
      exact nn_add K O _ _ (h p (List.Mem.head _)) i
    | isFalse k =>
      rw [u1_ne K dq _ _ _ _ k]
      exact i

end

/-! ## degrees -/

theorem len_app (m : List Nat) : ∀ n : List Nat, (n ++ m).length = n.length + m.length
  | [] => (Nat.zero_add _).symm
  | v :: n => by
    show (n ++ m).length + 1 = (n.length + 1) + m.length
    rw [len_app m n]
    lib_nat

theorem dg_app (D : Nat) (P S : MP) (h : DegLe D P) (h' : DegLe D S) : DegLe D (P ++ S) := fun t ht => by
  cases MPIdent.mem_app_or ht with
  | inl a => exact h t a
  | inr a => exact h' t a

theorem dg_sc (c : Q) (m : List Nat) (D : Nat) : ∀ P : MP, (∀ t, t ∈ P → m.length + t.2.length ≤ D) → DegLe D (mpScale c m P)
  | [], _ => fun _ k => nomatch k
  | (d, n) :: r, h => fun t ht => by
    cases ht with
    | head =>
      show (m ++ n).length ≤ D
      rw [len_app]
      exact h (d, n) (List.Mem.head _)
    | tail _ k => exact dg_sc c m D r (fun t ht => h t (List.Mem.tail _ ht)) t k

theorem dg_mul (a b : Nat) (S : MP) (hS : DegLe b S) : ∀ P : MP, DegLe a P → DegLe (a + b) (mpMul P S)
  | [], _ => fun _ k => nomatch k
  | (c, m) :: r, h => dg_app _ _ _ (dg_sc c m _ S (fun t ht => Nat.add_le_add (h (c, m) (List.Mem.head _)) (hS t ht))) (dg_mul a b S hS r (fun t ht => h t (List.Mem.tail _ ht)))

theorem dg_sm (s : Nat → MP) (hs : ∀ v, DegLe 1 (s v)) : ∀ m : List Nat, DegLe m.length (substMono s m)
  | [] => fun t ht => by
    cases ht with
    | head => exact Nat.le_refl 0
    | tail _ k => exact nomatch k
  | v :: m => by
    show DegLe (m.length + 1) (mpMul (s v) (substMono s m))
    rw [Nat.add_comm]
    exact dg_mul 1 m.length _ (dg_sm s hs m) _ (hs v)

theorem dg_sub (s : Nat → MP) (hs : ∀ v, DegLe 1 (s v)) (D : Nat) : ∀ P : MP, DegLe D P → DegLe D (subst s P)
  | [], _ => fun _ k => nomatch k
  | (c, m) :: r, h => dg_app _ _ _ (dg_sc c [] _ _ (fun t ht => by
      show 0 + t.2.length ≤ D
      rw [Nat.zero_add]
      exact Nat.le_trans (dg_sm s hs m t ht) (h (c, m) (List.Mem.head _)))) (dg_sub s hs D r (fun t ht => h t (List.Mem.tail _ ht)))

theorem dg_L (O : Nat → Nat → Q) (k : Nat) : DegLe 1 (Lsub O k) := fun t ht => by
  cases ht with
  | head => exact Nat.le_refl 1
  | tail _ h => cases h with
    | head => exact Nat.le_refl 1
    | tail _ h => cases h with
      | head => exact Nat.le_refl 1
      | tail _ h => cases h with
        | head => exact Nat.le_refl 1
        | tail _ h => exact nomatch h

/-! ## products from the right -/

/-- the product ρ τ in coordinates -/
def rm (τ ρ : Nat → Q) : Nat → Q := fun k => evP ρ (Lsub (qR ratR (τ 0) (τ 1) (τ 2) (τ 3)) k)

theorem rm0 (τ ρ : Nat → Q) : rm τ ρ 0 = (ratR.add (ratR.mul (τ 0) (ρ 0)) (ratR.add (ratR.mul (ratR.neg (τ 1)) (ρ 1)) (ratR.add (ratR.mul (ratR.neg (τ 2)) (ρ 2)) (ratR.mul (ratR.neg (τ 3)) (ρ 3))))) := by
  show (ratR.add (ratR.mul (τ 0) (ratR.mul (ρ 0) ratR.one)) (ratR.add (ratR.mul (ratR.neg (τ 1)) (ratR.mul (ρ 1) ratR.one)) (ratR.add (ratR.mul (ratR.neg (τ 2)) (ratR.mul (ρ 2) ratR.one)) (ratR.add (ratR.mul (ratR.neg (τ 3)) (ratR.mul (ρ 3) ratR.one)) ratR.zero)))) = _
  lib_ring

theorem rm1 (τ ρ : Nat → Q) : rm τ ρ 1 = (ratR.add (ratR.mul (τ 1) (ρ 0)) (ratR.add (ratR.mul (τ 0) (ρ 1)) (ratR.add (ratR.mul (τ 3) (ρ 2)) (ratR.mul (ratR.neg (τ 2)) (ρ 3))))) := by
  show (ratR.add (ratR.mul (τ 1) (ratR.mul (ρ 0) ratR.one)) (ratR.add (ratR.mul (τ 0) (ratR.mul (ρ 1) ratR.one)) (ratR.add (ratR.mul (τ 3) (ratR.mul (ρ 2) ratR.one)) (ratR.add (ratR.mul (ratR.neg (τ 2)) (ratR.mul (ρ 3) ratR.one)) ratR.zero)))) = _
  lib_ring

theorem rm2 (τ ρ : Nat → Q) : rm τ ρ 2 = (ratR.add (ratR.mul (τ 2) (ρ 0)) (ratR.add (ratR.mul (ratR.neg (τ 3)) (ρ 1)) (ratR.add (ratR.mul (τ 0) (ρ 2)) (ratR.mul (τ 1) (ρ 3))))) := by
  show (ratR.add (ratR.mul (τ 2) (ratR.mul (ρ 0) ratR.one)) (ratR.add (ratR.mul (ratR.neg (τ 3)) (ratR.mul (ρ 1) ratR.one)) (ratR.add (ratR.mul (τ 0) (ratR.mul (ρ 2) ratR.one)) (ratR.add (ratR.mul (τ 1) (ratR.mul (ρ 3) ratR.one)) ratR.zero)))) = _
  lib_ring

theorem rm3 (τ ρ : Nat → Q) : rm τ ρ 3 = (ratR.add (ratR.mul (τ 3) (ρ 0)) (ratR.add (ratR.mul (τ 2) (ρ 1)) (ratR.add (ratR.mul (ratR.neg (τ 1)) (ρ 2)) (ratR.mul (τ 0) (ρ 3))))) := by
  show (ratR.add (ratR.mul (τ 3) (ratR.mul (ρ 0) ratR.one)) (ratR.add (ratR.mul (τ 2) (ratR.mul (ρ 1) ratR.one)) (ratR.add (ratR.mul (ratR.neg (τ 1)) (ratR.mul (ρ 2) ratR.one)) (ratR.add (ratR.mul (τ 0) (ratR.mul (ρ 3) ratR.one)) ratR.zero)))) = _
  lib_ring

theorem mom_rr (τ : Nat → Q) (hτ : n4 τ = ratR.one) (F : MP) (hF : MPIdent.VarsLt 4 F) :
    momP (subst (Lsub (qR ratR (τ 0) (τ 1) (τ 2) (τ 3))) F) = momP F := by
  have o := qR_orthS ratR (τ 0) (τ 1) (τ 2) (τ 3)
  have n : nrm ratR (τ 0) (τ 1) (τ 2) (τ 3) = ratR.one := by
    rw [← hτ]
    unfold nrm n4
    lib_ring
  rw [n] at o
  exact (momP_subst _ ratR.one o F hF).trans (sumW_one F)

/-! ## the unit quaternions -/

/-- the coordinates -/
def co (a : H4 Q) : Nat → Q := pt4 a.w a.v.x a.v.y a.v.z

theorem co_un (u : Un ratR) : n4 (co u.1) = ratR.one := by
  refine Eq.trans ?_ u.2
  show ratR.add (ratR.add (ratR.mul u.1.w u.1.w) (ratR.mul u.1.v.x u.1.v.x)) (ratR.add (ratR.mul u.1.v.y u.1.v.y) (ratR.mul u.1.v.z u.1.v.z)) =
    ratR.add (ratR.mul u.1.w u.1.w) (ratR.add (ratR.add (ratR.mul u.1.v.x u.1.v.x) (ratR.mul u.1.v.y u.1.v.y)) (ratR.mul u.1.v.z u.1.v.z))
  lib_ring

theorem co_l : ∀ (a b : H4 Q) (k : Nat), k < 4 → lm (co a) (co b) k = co (qm ratR a b) k
  | ⟨a0, ⟨a1, a2, a3⟩⟩, ⟨b0, ⟨b1, b2, b3⟩⟩, 0, _ => by
    rw [SphStrict.lm0]
    show (ratR.add (ratR.mul a0 b0) (ratR.add (ratR.mul (ratR.neg a1) b1) (ratR.add (ratR.mul (ratR.neg a2) b2) (ratR.mul (ratR.neg a3) b3)))) = (ratR.add (ratR.mul a0 b0) (ratR.neg (ratR.add (ratR.add (ratR.mul a1 b1) (ratR.mul a2 b2)) (ratR.mul a3 b3))))
    lib_ring
  | ⟨a0, ⟨a1, a2, a3⟩⟩, ⟨b0, ⟨b1, b2, b3⟩⟩, 1, _ => by
    rw [SphStrict.lm1]
    show (ratR.add (ratR.mul a1 b0) (ratR.add (ratR.mul a0 b1) (ratR.add (ratR.mul (ratR.neg a3) b2) (ratR.mul a2 b3)))) = (ratR.add (ratR.add (ratR.mul a0 b1) (ratR.mul b0 a1)) (ratR.add (ratR.mul a2 b3) (ratR.neg (ratR.mul a3 b2))))
    lib_ring
  | ⟨a0, ⟨a1, a2, a3⟩⟩, ⟨b0, ⟨b1, b2, b3⟩⟩, 2, _ => by
    rw [SphStrict.lm2]
    show (ratR.add (ratR.mul a2 b0) (ratR.add (ratR.mul a3 b1) (ratR.add (ratR.mul a0 b2) (ratR.mul (ratR.neg a1) b3)))) = (ratR.add (ratR.add (ratR.mul a0 b2) (ratR.mul b0 a2)) (ratR.add (ratR.mul a3 b1) (ratR.neg (ratR.mul a1 b3))))
    lib_ring
  | ⟨a0, ⟨a1, a2, a3⟩⟩, ⟨b0, ⟨b1, b2, b3⟩⟩, 3, _ => by
    rw [SphStrict.lm3]
    show (ratR.add (ratR.mul a3 b0) (ratR.add (ratR.mul (ratR.neg a2) b1) (ratR.add (ratR.mul a1 b2) (ratR.mul a0 b3)))) = (ratR.add (ratR.add (ratR.mul a0 b3) (ratR.mul b0 a3)) (ratR.add (ratR.mul a1 b2) (ratR.neg (ratR.mul a2 b1))))
    lib_ring
  | _, _, n + 4, h => absurd (Nat.lt_of_le_of_lt (Nat.le_add_left 4 n) h) (Nat.lt_irrefl 4)

theorem co_r : ∀ (a b : H4 Q) (k : Nat), k < 4 → rm (co b) (co a) k = co (qm ratR a b) k
  | ⟨a0, ⟨a1, a2, a3⟩⟩, ⟨b0, ⟨b1, b2, b3⟩⟩, 0, _ => by
    rw [rm0]
    show (ratR.add (ratR.mul b0 a0) (ratR.add (ratR.mul (ratR.neg b1) a1) (ratR.add (ratR.mul (ratR.neg b2) a2) (ratR.mul (ratR.neg b3) a3)))) = (ratR.add (ratR.mul a0 b0) (ratR.neg (ratR.add (ratR.add (ratR.mul a1 b1) (ratR.mul a2 b2)) (ratR.mul a3 b3))))
    lib_ring
  | ⟨a0, ⟨a1, a2, a3⟩⟩, ⟨b0, ⟨b1, b2, b3⟩⟩, 1, _ => by
    rw [rm1]
    show (ratR.add (ratR.mul b1 a0) (ratR.add (ratR.mul b0 a1) (ratR.add (ratR.mul b3 a2) (ratR.mul (ratR.neg b2) a3)))) = (ratR.add (ratR.add (ratR.mul a0 b1) (ratR.mul b0 a1)) (ratR.add (ratR.mul a2 b3) (ratR.neg (ratR.mul a3 b2))))
    lib_ring
  | ⟨a0, ⟨a1, a2, a3⟩⟩, ⟨b0, ⟨b1, b2, b3⟩⟩, 2, _ => by
    rw [rm2]
    show (ratR.add (ratR.mul b2 a0) (ratR.add (ratR.mul (ratR.neg b3) a1) (ratR.add (ratR.mul b0 a2) (ratR.mul b1 a3)))) = (ratR.add (ratR.add (ratR.mul a0 b2) (ratR.mul b0 a2)) (ratR.add (ratR.mul a3 b1) (ratR.neg (ratR.mul a1 b3))))
    lib_ring
  | ⟨a0, ⟨a1, a2, a3⟩⟩, ⟨b0, ⟨b1, b2, b3⟩⟩, 3, _ => by
    rw [rm3]
    show (ratR.add (ratR.mul b3 a0) (ratR.add (ratR.mul b2 a1) (ratR.add (ratR.mul (ratR.neg b1) a2) (ratR.mul b0 a3)))) = (ratR.add (ratR.add (ratR.mul a0 b3) (ratR.mul b0 a3)) (ratR.add (ratR.mul a1 b2) (ratR.neg (ratR.mul a2 b1))))
    lib_ring
  | _, _, n + 4, h => absurd (Nat.lt_of_le_of_lt (Nat.le_add_left 4 n) h) (Nat.lt_irrefl 4)

theorem h4e : ∀ (a b : H4 Q), a.w = b.w → a.v.x = b.v.x → a.v.y = b.v.y → a.v.z = b.v.z → a = b
  | ⟨a0, ⟨a1, a2, a3⟩⟩, ⟨b0, ⟨b1, b2, b3⟩⟩, h0, h1, h2, h3 => by
    cases (h0 : a0 = b0)
    cases (h1 : a1 = b1)
    cases (h2 : a2 = b2)
    cases (h3 : a3 = b3)
    rfl

def dqU (a b : Un ratR) : Decidable (a = b) :=
  match LibSqrtLip.decQ a.1.w b.1.w with
  | isFalse h => isFalse (fun e => h (by rw [e]))
  | isTrue h0 => match LibSqrtLip.decQ a.1.v.x b.1.v.x with
    | isFalse h => isFalse (fun e => h (by rw [e]))
    | isTrue h1 => match LibSqrtLip.decQ a.1.v.y b.1.v.y with
      | isFalse h => isFalse (fun e => h (by rw [e]))
      | isTrue h2 => match LibSqrtLip.decQ a.1.v.z b.1.v.z with
        | isFalse h => isFalse (fun e => h (by rw [e]))
        | isTrue h3 => isTrue (un_ext ratR a b (h4e _ _ h0 h1 h2 h3))

/-- the point of a list of coordinates -/
def un (ρ : Nat → Q) (h : n4 ρ = ratR.one) : Un ratR := ⟨⟨ρ 0, ⟨ρ 1, ρ 2, ρ 3⟩⟩, by
  rw [← h]
  show ratR.add (ratR.mul (ρ 0) (ρ 0)) (ratR.add (ratR.add (ratR.mul (ρ 1) (ρ 1)) (ratR.mul (ρ 2) (ρ 2))) (ratR.mul (ρ 3) (ρ 3))) =
    ratR.add (ratR.add (ratR.mul (ρ 0) (ρ 0)) (ratR.mul (ρ 1) (ρ 1))) (ratR.add (ratR.mul (ρ 2) (ρ 2)) (ratR.mul (ρ 3) (ρ 3)))
  lib_ring⟩

theorem co_pt (ρ : Nat → Q) (h : n4 ρ = ratR.one) : ∀ k, k < 4 → co (un ρ h).1 k = ρ k
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | n + 4, k => absurd (Nat.lt_of_le_of_lt (Nat.le_add_left 4 n) k) (Nat.lt_irrefl 4)

/-- the weighted points -/
def att (w : (Nat → Q) → Q) : (l : List (Nat → Q)) → UL l → List (Un ratR × Q)
  | [], _ => []
  | ρ :: l, h => (un ρ (h ρ (List.Mem.head _)), w ρ) :: att w l (fun σ hs => h σ (List.Mem.tail _ hs))

theorem att_sm (w : (Nat → Q) → Q) (f : Un ratR → Q) (P : MP) (hP : MPIdent.VarsLt 4 P) (hf : ∀ u, f u = evP (co u.1) P) : ∀ (l : List (Nat → Q)) (h : UL l),
    sm ratR (fun p => ratR.mul p.2 (f p.1)) (att w l h) = sm ratR (fun ρ => ratR.mul (w ρ) (evP ρ P)) l
  | [], _ => rfl
  | ρ :: l, h => by
    show ratR.add (ratR.mul (w ρ) (f (un ρ (h ρ (List.Mem.head _))))) (sm ratR (fun p => ratR.mul p.2 (f p.1)) (att w l _)) = ratR.add (ratR.mul (w ρ) (evP ρ P)) (sm ratR (fun ρ => ratR.mul (w ρ) (evP ρ P)) l)
    refine (congrArg (ratR.add _) (att_sm w f P hP hf l (fun σ hs => h σ (List.Mem.tail _ hs)))).trans ?_
    rw [hf, MPIdent.evP_agree (co_pt ρ (h ρ (List.Mem.head _))) P hP]

theorem att_nn (w : (Nat → Q) → Q) : ∀ (l : List (Nat → Q)) (h : UL l), (∀ ρ, ρ ∈ l → ratO.le ratR.zero (w ρ)) → ∀ p, p ∈ att w l h → ratO.le ratR.zero p.2
  | [], _, _ => fun _ k => nomatch k
  | ρ :: l, h, n => fun p hp => by
    cases hp with
    | head => exact n ρ (List.Mem.head _)
    | tail _ k => exact att_nn w l _ (fun σ hs => n σ (List.Mem.tail _ hs)) p k

/-- **the polynomials of degree at most D** -/
def Pd (D : Nat) (f : Un ratR → Q) : Prop := ∃ P : MP, MPIdent.VarsLt 4 P ∧ DegLe D P ∧ ∀ u, f u = evP (co u.1) P

/-- **one link** -/
theorem one (D : Nat) : ∃ (w : Un ratR → Q) (l : List (Un ratR)), (∀ u, ratO.le ratR.zero (w u)) ∧ sm ratR w l = ratR.one ∧
    ∀ f, Pd D f → Ri ratR (unG ratR) w l f ∧ Li ratR (unG ratR) w l f := by
  obtain ⟨w, l, hu, h0, hx⟩ := CubSph.cub D
  have key : ∀ (f : Un ratR → Q) (P : MP), MPIdent.VarsLt 4 P → DegLe D P → (∀ u, f u = evP (co u.1) P) → I ratR (wl ratR dqU (att w l hu)) (ks dqU (att w l hu)) f = momP P := fun f P v d h => by
    refine (ded ratR dqU f (att w l hu)).symm.trans ((att_sm w f P v h l hu).trans ?_)
    exact hx P v d
  refine ⟨wl ratR dqU (att w l hu), ks dqU (att w l hu), fun u => wl_nn ratR ratO dqU u _ (att_nn w l hu h0), ?_, fun f hf => ?_⟩
  · have a := key (fun _ => ratR.one) (mpC ratR.one) (MPIdent.vl_C 4 _) (fun t ht => by
      cases ht with
      | head => exact Nat.zero_le D
      | tail _ k => exact nomatch k) (fun u => (evP_C (co u.1) ratR.one).symm)
    rw [SphStrict.mom_c] at a
    refine Eq.trans (sm_cg ratR _ _ (fun u => ?_) _) a
    show wl ratR dqU (att w l hu) u = ratR.mul (wl ratR dqU (att w l hu) u) ratR.one
    generalize wl ratR dqU (att w l hu) u = x
    lib_ring
  · obtain ⟨P, v, d, h⟩ := hf
    refine ⟨fun g => ?_, fun g => ?_⟩
    · rw [key f P v d h, ← mom_rr (co g.1) (co_un g) P v]
      refine key _ _ (MPIdent.vl_subst (fun k => HaarInv.vl_L _ k) P) (dg_sub _ (dg_L _) D P d) (fun u => ?_)
      rw [evP_subst, h]
      exact (MPIdent.evP_agree (co_r u.1 g.1) P v).symm
    · rw [key f P v d h, ← mom_rot (co g.1) (co_un g) P v]
      refine key _ _ (MPIdent.vl_subst (fun k => HaarInv.vl_L _ k) P) (dg_sub _ (dg_L _) D P d) (fun u => ?_)
      rw [evP_subst, h]
      exact (MPIdent.evP_agree (co_l g.1 u.1) P v).symm

/-! ## n links -/

theorem pd_sm {B : Type} (D : Nat) (c : B → Q) (F : Un ratR → B → Q) (h : ∀ y, Pd D (fun x => F x y)) : ∀ l : List B, Pd D (fun x => sm ratR (fun y => ratR.mul (c y) (F x y)) l)
  | [] => ⟨[], fun _ k => (nomatch k), fun _ k => (nomatch k), fun _ => rfl⟩
  | y :: l => by
    obtain ⟨P, v, d, e⟩ := h y
    obtain ⟨S, v', d', e'⟩ := pd_sm D c F h l
    refine ⟨mpAdd (mpScale (c y) [] P) S, MPIdent.vl_app (SphGram.vs _ _ v) v', dg_app D _ _ (dg_sc _ [] D P (fun t ht => by
      show 0 + t.2.length ≤ D
      rw [Nat.zero_add]
      exact d t ht)) d', fun u => ?_⟩
    rw [evP_add, SphGram.ev_s, ← e u, ← e' u]
    rfl

/-- polynomials of degree at most D in every link -/
def PN (D : Nat) : (n : Nat) → (Cf ratR n → Q) → Prop
  | 0, _ => True
  | n + 1, F => (∀ y : Cf ratR n, Pd D (fun x => F (x, y))) ∧ ∀ x : Un ratR, PN D n (fun y => F (x, y))

section
variable (w : Un ratR → Q) (l : List (Un ratR))

/-- the weights and the points for n links -/
def wn : (n : Nat) → Cf ratR n → Q
  | 0 => fun _ => ratR.one
  | n + 1 => ww ratR w (wn n)
def ln : (n : Nat) → List (Cf ratR n)
  | 0 => [()]
  | n + 1 => px (ln n) l

theorem wn_nn (w0 : ∀ u, ratO.le ratR.zero (w u)) : ∀ n (x : Cf ratR n), ratO.le ratR.zero (wn w n x)
  | 0, _ => IntBox.one_nn'
  | n + 1, x => ratO.mul_nonneg _ _ (w0 x.1) (wn_nn w0 n x.2)

theorem wn_one (h : sm ratR w l = ratR.one) : ∀ n, sm ratR (wn w n) (ln l n) = ratR.one
  | 0 => by
    show ratR.add ratR.one ratR.zero = ratR.one
    lib_ring
  | n + 1 => by
    show sm ratR (ww ratR w (wn w n)) (px (ln l n) l) = ratR.one
    rw [sm_px]
    refine Eq.trans (sm_cg ratR _ w (fun x => ?_) l) h
    refine Eq.trans (sm_sc ratR (w x) (wn w n) (ln l n)) ?_
    rw [wn_one h n]
    lib_ring

/-- **n links** -/
theorem conf (D : Nat) (h : ∀ f, Pd D f → Ri ratR (unG ratR) w l f ∧ Li ratR (unG ratR) w l f) : ∀ (n : Nat) (F : Cf ratR n → Q), PN D n F →
    Ri ratR (cfG ratR n) (wn w n) (ln l n) F ∧ Li ratR (cfG ratR n) (wn w n) (ln l n) F
  | 0, _, _ => ⟨fun _ => rfl, fun _ => rfl⟩
  | n + 1, F, hF => by
    have s : Pd D (fun x => I ratR (wn w n) (ln l n) (fun y => F (x, y))) := pd_sm D (wn w n) (fun x y => F (x, y)) hF.1 (ln l n)
    refine ⟨fun g => ?_, fun g => ?_⟩
    · show I ratR (ww ratR w (wn w n)) (px (ln l n) l) (fun z => F ((unG ratR).mu z.1 g.1, (cfG ratR n).mu z.2 g.2)) = I ratR (ww ratR w (wn w n)) (px (ln l n) l) F
      refine (I_pr ratR w l (wn w n) (ln l n) (fun z : Un ratR × Cf ratR n => F ((unG ratR).mu z.1 g.1, (cfG ratR n).mu z.2 g.2))).trans (Eq.trans ?_ (I_pr ratR w l (wn w n) (ln l n) F).symm)
      refine Eq.trans ?_ ((h _ s).1 g.1)
      exact I_cg ratR w l _ _ (fun x => (conf D h n (fun y => F ((unG ratR).mu x g.1, y)) (hF.2 _)).1 g.2)
    · show I ratR (ww ratR w (wn w n)) (px (ln l n) l) (fun z => F ((unG ratR).mu g.1 z.1, (cfG ratR n).mu g.2 z.2)) = I ratR (ww ratR w (wn w n)) (px (ln l n) l) F
      refine (I_pr ratR w l (wn w n) (ln l n) (fun z : Un ratR × Cf ratR n => F ((unG ratR).mu g.1 z.1, (cfG ratR n).mu g.2 z.2))).trans (Eq.trans ?_ (I_pr ratR w l (wn w n) (ln l n) F).symm)
      refine Eq.trans ?_ ((h _ s).2 g.1)
      exact I_cg ratR w l _ _ (fun x => (conf D h n (fun y => F ((unG ratR).mu g.1 x, y)) (hF.2 _)).2 g.2)

end

end LinkInv

#print axioms LinkInv.ded
#print axioms LinkInv.wl_nn
#print axioms LinkInv.dg_sub
#print axioms LinkInv.mom_rr
#print axioms LinkInv.co_l
#print axioms LinkInv.co_r
#print axioms LinkInv.dqU
#print axioms LinkInv.att_sm
#print axioms LinkInv.one
#print axioms LinkInv.pd_sm
#print axioms LinkInv.wn_nn
#print axioms LinkInv.wn_one
#print axioms LinkInv.conf
