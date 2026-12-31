/-
  ym/PolyMap — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 30c-4): the class of functions of ym/LinkInv is closed
  under the operations which occur in ym/InvLoss, with the degrees.
    pd_le, pd_ad, pd_sc, pd_mu, pd_c     one link: a larger degree, sums, multiples, products, constants
    Pm        a map of the unit quaternions whose coordinates are polynomials of degree ≤ k; products, inverses, constants, the identity
    pd_cmp    **f of degree D after a map of degree k has degree D k**
    pn_…, PM  the same for n links, for maps which act link by link
  So a word in the group such as y ↦ y a y composed with a function of the class is in the class.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.LinkInv

namespace PolyMap

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing SphPos LeftInv
open HomPos (pt4)
open GaussSum CellLoss TwistGap SheetSum GroupMv SliceGp CubLink LinkInv

theorem dg_le (D E : Nat) (h : D ≤ E) (P : MP) (d : DegLe D P) : DegLe E P := fun t ht => Nat.le_trans (d t ht) h

theorem pd_le (D E : Nat) (h : D ≤ E) (f : Un ratR → Q) : Pd D f → Pd E f := fun ⟨P, v, d, e⟩ => ⟨P, v, dg_le D E h P d, e⟩

theorem pd_cg (D : Nat) (f g : Un ratR → Q) (h : ∀ u, g u = f u) : Pd D f → Pd D g := fun ⟨P, v, d, e⟩ => ⟨P, v, d, fun u => (h u).trans (e u)⟩

theorem dg_c (D : Nat) (c : Q) : DegLe D (mpC c) := fun t ht => by
  cases ht with
  | head => exact Nat.zero_le D
  | tail _ k => exact nomatch k

theorem pd_c (D : Nat) (c : Q) : Pd D (fun _ => c) := ⟨mpC c, MPIdent.vl_C 4 _, dg_c D c, fun u => (evP_C _ c).symm⟩

theorem pd_ad (D : Nat) (f g : Un ratR → Q) : Pd D f → Pd D g → Pd D (fun u => ratR.add (f u) (g u)) := fun ⟨P, v, d, e⟩ ⟨S, v', d', e'⟩ =>
  ⟨mpAdd P S, MPIdent.vl_app v v', dg_app D _ _ d d', fun u => by rw [evP_add, ← e u, ← e' u]; rfl⟩

theorem pd_sc (D : Nat) (c : Q) (f : Un ratR → Q) : Pd D f → Pd D (fun u => ratR.mul c (f u)) := fun ⟨P, v, d, e⟩ =>
  ⟨mpScale c [] P, SphGram.vs _ _ v, dg_sc _ [] D P (fun t ht => by
    show 0 + t.2.length ≤ D
    rw [Nat.zero_add]
    exact d t ht), fun u => by rw [SphGram.ev_s, ← e u]⟩

theorem pd_ng (D : Nat) (f : Un ratR → Q) (h : Pd D f) : Pd D (fun u => ratR.neg (f u)) :=
  pd_cg D _ _ (fun u => by
    show ratR.neg (f u) = ratR.mul (ratR.neg ratR.one) (f u)
    lib_ring) (pd_sc D (ratR.neg ratR.one) f h)

theorem pd_mu (D E : Nat) (f g : Un ratR → Q) : Pd D f → Pd E g → Pd (D + E) (fun u => ratR.mul (f u) (g u)) := fun ⟨P, v, d, e⟩ ⟨S, v', d', e'⟩ =>
  ⟨mpMul P S, MPIdent.vl_mul v' v, dg_mul D E S d' P d, fun u => by rw [evP_mul, ← e u, ← e' u]; rfl⟩

/-! ## maps -/

/-- the coordinates of φ are polynomials of degree at most k -/
def Pm (k : Nat) (φ : Un ratR → Un ratR) : Prop := ∀ i, Pd k (fun u => co (φ u).1 i)

theorem dg_smk (k : Nat) (s : Nat → MP) (hs : ∀ v, DegLe k (s v)) : ∀ m : List Nat, DegLe (m.length * k) (substMono s m)
  | [] => fun t ht => by
    cases ht with
    | head => exact Nat.zero_le _
    | tail _ k => exact nomatch k
  | v :: m => by
    show DegLe ((m.length + 1) * k) (mpMul (s v) (substMono s m))
    have e : (m.length + 1) * k = k + m.length * k := by lib_nat
    rw [e]
    exact dg_mul k _ _ (dg_smk k s hs m) _ (hs v)

theorem dg_subk (k : Nat) (s : Nat → MP) (hs : ∀ v, DegLe k (s v)) (D : Nat) : ∀ P : MP, DegLe D P → DegLe (D * k) (subst s P)
  | [], _ => fun _ h => nomatch h
  | (c, m) :: r, h => dg_app _ _ _ (dg_sc c [] _ _ (fun t ht => by
      show 0 + t.2.length ≤ D * k
      rw [Nat.zero_add]
      exact Nat.le_trans (dg_smk k s hs m t ht) (Nat.mul_le_mul (h (c, m) (List.Mem.head _)) (Nat.le_refl k)))) (dg_subk k s hs D r (fun t ht => h t (List.Mem.tail _ ht)))

/-- **a polynomial after a map** -/
theorem pd_cmp (D k : Nat) (f : Un ratR → Q) (φ : Un ratR → Un ratR) (hφ : Pm k φ) : Pd D f → Pd (D * k) (fun u => f (φ u)) := fun ⟨P, v, d, e⟩ => by
  obtain ⟨P0, v0, d0, e0⟩ := hφ 0
  obtain ⟨P1, v1, d1, e1⟩ := hφ 1
  obtain ⟨P2, v2, d2, e2⟩ := hφ 2
  obtain ⟨P3, v3, d3, e3⟩ := hφ 3
  let s : Nat → MP := fun i => match i with
    | 0 => P0
    | 1 => P1
    | 2 => P2
    | _ + 3 => P3
  have hv : ∀ i, MPIdent.VarsLt 4 (s i) := fun i => match i with
    | 0 => v0
    | 1 => v1
    | 2 => v2
    | _ + 3 => v3
  have hd : ∀ i, DegLe k (s i) := fun i => match i with
    | 0 => d0
    | 1 => d1
    | 2 => d2
    | _ + 3 => d3
  have he : ∀ u i, co (φ u).1 i = evP (co u.1) (s i) := fun u i => match i with
    | 0 => e0 u
    | 1 => e1 u
    | 2 => e2 u
    | _ + 3 => e3 u
  refine ⟨subst s P, MPIdent.vl_subst hv P, dg_subk k s hd D P d, fun u => ?_⟩
  rw [evP_subst]
  exact (e (φ u)).trans (HaarInv.evP_ext (he u) P)

theorem pm_le (j k : Nat) (h : j ≤ k) (φ : Un ratR → Un ratR) (hφ : Pm j φ) : Pm k φ := fun i => pd_le j k h _ (hφ i)

theorem pm_c (k : Nat) (a : Un ratR) : Pm k (fun _ => a) := fun i => pd_c k _

theorem pm_id : Pm 1 (fun u => u) := fun i => by
  have key : ∀ j, j < 4 → (∀ u : Un ratR, co u.1 i = co u.1 j) → Pd 1 (fun u => co u.1 i) := fun j hj h =>
    ⟨mpV j, MPIdent.vl_V hj, fun t ht => by
      cases ht with
      | head => exact Nat.le_refl 1
      | tail _ k => exact (nomatch k), fun u => (h u).trans (evP_V _ j).symm⟩
  match i with
  | 0 => exact key 0 (by decide) (fun _ => rfl)
  | 1 => exact key 1 (by decide) (fun _ => rfl)
  | 2 => exact key 2 (by decide) (fun _ => rfl)
  | _ + 3 => exact key 3 (by decide) (fun _ => rfl)

theorem pm_iv (k : Nat) (φ : Un ratR → Un ratR) (h : Pm k φ) : Pm k (fun u => (unG ratR).iv (φ u)) := fun i => match i with
  | 0 => h 0
  | 1 => pd_ng k _ (h 1)
  | 2 => pd_ng k _ (h 2)
  | _ + 3 => pd_ng k _ (h 3)

theorem pm_mu (j k : Nat) (φ ψ : Un ratR → Un ratR) (h : Pm j φ) (g : Pm k ψ) : Pm (j + k) (fun u => (unG ratR).mu (φ u) (ψ u)) := by
  have p : ∀ a b, Pd (j + k) (fun u => ratR.mul (co (φ u).1 a) (co (ψ u).1 b)) := fun a b => pd_mu j k _ _ (h a) (g b)
  have q : ∀ a b, Pd (j + k) (fun u => ratR.mul (co (ψ u).1 b) (co (φ u).1 a)) := fun a b => pd_cg _ _ _ (fun u => ratR.mul_comm _ _) (p a b)
  have c : ∀ a b a' b' a'' b'' a''' b''', Pd (j + k) (fun u => ratR.add (ratR.add (ratR.mul (co (φ u).1 a) (co (ψ u).1 b)) (ratR.mul (co (ψ u).1 b') (co (φ u).1 a')))
      (ratR.add (ratR.mul (co (φ u).1 a'') (co (ψ u).1 b'')) (ratR.neg (ratR.mul (co (φ u).1 a''') (co (ψ u).1 b'''))))) := fun a b a' b' a'' b'' a''' b''' =>
    pd_ad _ _ _ (pd_ad _ _ _ (p a b) (q a' b')) (pd_ad _ _ _ (p a'' b'') (pd_ng _ _ (p a''' b''')))
  exact fun i => match i with
  | 0 => pd_ad _ _ _ (p 0 0) (pd_ng _ _ (pd_ad _ _ _ (pd_ad _ _ _ (p 1 1) (p 2 2)) (p 3 3)))
  | 1 => c 0 1 1 0 2 3 3 2
  | 2 => c 0 2 2 0 3 1 1 3
  | _ + 3 => c 0 3 3 0 1 2 2 1

/-! ## n links -/

theorem pn_le (D E : Nat) (h : D ≤ E) : ∀ (n : Nat) (F : Cf ratR n → Q), PN D n F → PN E n F
  | 0, _, _ => trivial
  | n + 1, _, hF => ⟨fun y => pd_le D E h _ (hF.1 y), fun x => pn_le D E h n _ (hF.2 x)⟩

theorem pn_cg (D : Nat) : ∀ (n : Nat) (F G : Cf ratR n → Q), (∀ x, G x = F x) → PN D n F → PN D n G
  | 0, _, _, _, _ => trivial
  | n + 1, _, _, h, hF => ⟨fun y => pd_cg D _ _ (fun x => h (x, y)) (hF.1 y), fun x => pn_cg D n _ _ (fun y => h (x, y)) (hF.2 x)⟩

theorem pn_c (D : Nat) (c : Q) : ∀ n : Nat, PN D n (fun _ => c)
  | 0 => trivial
  | n + 1 => ⟨fun _ => pd_c D c, fun _ => pn_c D c n⟩

theorem pn_ad (D : Nat) : ∀ (n : Nat) (F G : Cf ratR n → Q), PN D n F → PN D n G → PN D n (fun x => ratR.add (F x) (G x))
  | 0, _, _, _, _ => trivial
  | n + 1, _, _, hF, hG => ⟨fun y => pd_ad D _ _ (hF.1 y) (hG.1 y), fun x => pn_ad D n _ _ (hF.2 x) (hG.2 x)⟩

theorem pn_mu (D E : Nat) : ∀ (n : Nat) (F G : Cf ratR n → Q), PN D n F → PN E n G → PN (D + E) n (fun x => ratR.mul (F x) (G x))
  | 0, _, _, _, _ => trivial
  | n + 1, _, _, hF, hG => ⟨fun y => pd_mu D E _ _ (hF.1 y) (hG.1 y), fun x => pn_mu D E n _ _ (hF.2 x) (hG.2 x)⟩

/-- **finite sums** -/
theorem pn_sm {B : Type} (D : Nat) (c : B → Q) (l : List B) : ∀ (n : Nat) (F : Cf ratR n → B → Q), (∀ b, PN D n (fun x => F x b)) → PN D n (fun x => sm ratR (fun b => ratR.mul (c b) (F x b)) l)
  | 0, _, _ => trivial
  | n + 1, F, h => ⟨fun y => pd_sm D c (fun x b => F (x, y) b) (fun b => (h b).1 y) l, fun x => pn_sm D c l n (fun y b => F (x, y) b) (fun b => (h b).2 x)⟩

/-- maps which act link by link, with coordinates of degree at most k -/
def PM (k : Nat) : (n : Nat) → (Cf ratR n → Cf ratR n) → Prop
  | 0, _ => True
  | n + 1, φ => ∃ (a : Un ratR → Un ratR) (b : Cf ratR n → Cf ratR n), Pm k a ∧ PM k n b ∧ ∀ (x : Un ratR) (y : Cf ratR n), φ (x, y) = (a x, b y)

theorem cm_le (j k : Nat) (h : j ≤ k) : ∀ (n : Nat) (φ : Cf ratR n → Cf ratR n), PM j n φ → PM k n φ
  | 0, _, _ => trivial
  | n + 1, _, ⟨a, b, ha, hb, e⟩ => ⟨a, b, pm_le j k h a ha, cm_le j k h n b hb, e⟩

theorem cm_c (k : Nat) : ∀ (n : Nat) (a : Cf ratR n), PM k n (fun _ => a)
  | 0, _ => trivial
  | n + 1, (a, b) => ⟨fun _ => a, fun _ => b, pm_c k a, cm_c k n b, fun _ _ => rfl⟩

theorem cm_id : ∀ n : Nat, PM 1 n (fun x => x)
  | 0 => trivial
  | n + 1 => ⟨fun x => x, fun y => y, pm_id, cm_id n, fun _ _ => rfl⟩

theorem cm_iv (k : Nat) : ∀ (n : Nat) (φ : Cf ratR n → Cf ratR n), PM k n φ → PM k n (fun x => (cfG ratR n).iv (φ x))
  | 0, _, _ => trivial
  | n + 1, φ, ⟨a, b, ha, hb, e⟩ => ⟨fun x => (unG ratR).iv (a x), fun y => (cfG ratR n).iv (b y), pm_iv k a ha, cm_iv k n b hb, fun x y => by
    show (cfG ratR (n + 1)).iv (φ (x, y)) = _
    rw [e x y]
    rfl⟩

theorem cm_mu (j k : Nat) : ∀ (n : Nat) (φ ψ : Cf ratR n → Cf ratR n), PM j n φ → PM k n ψ → PM (j + k) n (fun x => (cfG ratR n).mu (φ x) (ψ x))
  | 0, _, _, _, _ => trivial
  | n + 1, φ, ψ, ⟨a, b, ha, hb, e⟩, ⟨a', b', ha', hb', e'⟩ => ⟨fun x => (unG ratR).mu (a x) (a' x), fun y => (cfG ratR n).mu (b y) (b' y), pm_mu j k a a' ha ha', cm_mu j k n b b' hb hb', fun x y => by
    show (cfG ratR (n + 1)).mu (φ (x, y)) (ψ (x, y)) = _
    rw [e x y, e' x y]
    rfl⟩

/-- **a function of the class after a map** -/
theorem pn_cmp (D k : Nat) : ∀ (n : Nat) (F : Cf ratR n → Q) (φ : Cf ratR n → Cf ratR n), PM k n φ → PN D n F → PN (D * k) n (fun x => F (φ x))
  | 0, _, _, _, _ => trivial
  | n + 1, F, φ, ⟨a, b, ha, hb, e⟩, hF => ⟨fun y => pd_cg _ _ _ (fun x => congrArg F (e x y)) (pd_cmp D k (fun x => F (x, b y)) a ha (hF.1 (b y))),
      fun x => pn_cg _ n _ _ (fun y => congrArg F (e x y)) (pn_cmp D k n (fun y => F (a x, y)) b hb (hF.2 (a x)))⟩

end PolyMap

#print axioms PolyMap.pd_ad
#print axioms PolyMap.pd_mu
#print axioms PolyMap.pd_cmp
#print axioms PolyMap.pm_id
#print axioms PolyMap.pm_iv
#print axioms PolyMap.pm_mu
#print axioms PolyMap.pn_le
#print axioms PolyMap.pn_c
#print axioms PolyMap.pn_mu
#print axioms PolyMap.pn_sm
#print axioms PolyMap.cm_c
#print axioms PolyMap.cm_id
#print axioms PolyMap.cm_iv
#print axioms PolyMap.cm_mu
#print axioms PolyMap.pn_cmp
