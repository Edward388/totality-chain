/-
  lang/ZPRing — the integer polynomial ring ℤ[y] as a DetChain.CRing (tool P1b'), so that identities in ℤ[y] can
  be proved by lib_ring. Elements are trimmed coefficient lists (trimZ p = p). trimZ depends only on the
  coefficients (trim_of_peq), so two trimmed lists with the same coefficients are equal, and every ring law reduces
  to a coefficientwise identity (cf_trim, cf_addZ, ZPMod.mul_assoc_cf, ...).
    trim_zero, trim_of_peq     all coefficients 0 ⇒ trimZ p = []; PEq p q ⇒ trimZ p = trimZ q
    T, nz, eqT                 trimmed lists, the normal form, equality from PEq
    mul_congr_l                PEq p p' ⇒ PEq (p q) (p' q)
    polyR                      ℤ[y] as a CRing
  Lean 4 core plus lang/ZPMod and lib/RingTac; proofs by hand, no axioms.
-/
import lang.ZPMod
import lang.CompY1
import lib.RingTac

namespace ZPRing

open NumField ZPDeg ZPDeg2 ZPRed ZPMod

theorem trim_zero : ∀ q : ZP, (∀ i, cf q i = 0) → trimZ q = []
  | [], _ => rfl
  | a :: q, h => by
    have ha : a = 0 := h 0
    have hq := trim_zero q (fun i => h (i + 1))
    subst ha
    show (match trimZ q with | [] => if isZ 0 then [] else [0] | b :: r => 0 :: b :: r) = []
    (rw [hq]) <;> rfl

theorem trim_of_peq : ∀ p q : ZP, PEq p q → trimZ p = trimZ q
  | [], q, h => (trim_zero q (fun i => (h i).symm.trans (cf_nil i))).symm
  | a :: p, [], h => trim_zero (a :: p) (fun i => (h i).trans (cf_nil i))
  | a :: p, b :: q, h => by
    have hab : a = b := h 0
    rw [trim_cons, trim_cons, trim_of_peq p q (fun i => h (i + 1)), hab]

/-- trimmed coefficient lists. -/
def T : Type := { p : ZP // trimZ p = p }

theorem ext : ∀ a b : T, a.1 = b.1 → a = b
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

/-- equality of trimmed lists from equal coefficients. -/
theorem eqT (a b : T) (h : PEq a.1 b.1) : a = b :=
  ext a b (a.2.symm.trans ((trim_of_peq _ _ h).trans b.2))

/-- the normal form of p. -/
def nz (p : ZP) : T := ⟨trimZ p, trim_of_peq (trimZ p) p (cf_trim p)⟩

theorem cf_nz (p : ZP) (i : Nat) : cf (nz p).1 i = cf p i := cf_trim p i

theorem mul_congr_l (q : ZP) (p p' : ZP) (h : PEq p p') : PEq (mulZ p q) (mulZ p' q) := fun k => by
  have hD : ∀ i, cf (addZ p (scZ (-1) p')) i = 0 := fun i => by
    rw [cf_addZ, cf_scZ, h i]
    lib_int
  have e : cf (mulZ p q) k + -1 * cf (mulZ p' q) k = 0 := by
    rw [← mul_sc_left (-1) q p' k, ← cf_mul_addZ q p (scZ (-1) p') k]
    exact mul_zero_left q _ hD k
  calc cf (mulZ p q) k = (cf (mulZ p q) k + -1 * cf (mulZ p' q) k) + cf (mulZ p' q) k := by lib_int
    _ = 0 + cf (mulZ p' q) k := by rw [e]
    _ = cf (mulZ p' q) k := by lib_int

def add (a b : T) : T := nz (addZ a.1 b.1)
def mul (a b : T) : T := nz (mulZ a.1 b.1)
def neg (a : T) : T := nz (negZ a.1)
def zero : T := nz []
def one : T := nz [1]

theorem cfA (a b : T) (i : Nat) : cf (add a b).1 i = cf a.1 i + cf b.1 i := by
  show cf (trimZ (addZ a.1 b.1)) i = _
  rw [cf_trim, cf_addZ]

theorem cfM (a b : T) (i : Nat) : cf (mul a b).1 i = cf (mulZ a.1 b.1) i := cf_trim _ i

theorem cfN (a : T) (i : Nat) : cf (neg a).1 i = - cf a.1 i := by
  show cf (trimZ (negZ a.1)) i = _
  rw [cf_trim, cf_negZ]

theorem cf0 (i : Nat) : cf zero.1 i = 0 := cf_trim [] i

theorem mul_assoc' (a b c : T) : mul (mul a b) c = mul a (mul b c) := eqT _ _ fun i => by
  rw [cfM, cfM, mul_congr_l c.1 _ _ (cfM a b) i, mul_comm_cf a.1 (mul b c).1 i,
    mul_congr_l a.1 _ _ (cfM b c) i, mul_comm_cf (mulZ b.1 c.1) a.1 i, mul_assoc_cf]

theorem mul_comm' (a b : T) : mul a b = mul b a := eqT _ _ fun i => by
  rw [cfM, cfM, mul_comm_cf]

theorem one_mul' (a : T) : mul one a = a := eqT _ _ fun i => by
  rw [cfM, mul_congr_l a.1 one.1 [1] (cf_nz [1]) i, CompY1.cf_one]

theorem distrib' (a b c : T) : mul a (add b c) = add (mul a b) (mul a c) := eqT _ _ fun i => by
  rw [cfM, cfA, cfM, cfM, mul_comm_cf a.1 (add b c).1 i, mul_congr_l a.1 (add b c).1 (addZ b.1 c.1) (cf_nz _) i, cf_mul_addZ,
    mul_comm_cf b.1 a.1 i, mul_comm_cf c.1 a.1 i]

/-- **ℤ[y] as a commutative ring**. -/
def polyR : DetChain.CRing T where
  add := add
  mul := mul
  neg := neg
  zero := zero
  one := one
  add_assoc := fun a b c => eqT _ _ fun i => by
    rw [cfA, cfA, cfA, cfA]
    lib_int
  add_comm := fun a b => eqT _ _ fun i => by
    rw [cfA, cfA]
    lib_int
  zero_add := fun a => eqT _ _ fun i => by
    rw [cfA, cf0]
    lib_int
  add_neg := fun a => eqT _ _ fun i => by
    rw [cfA, cfN, cf0]
    lib_int
  mul_assoc := mul_assoc'
  mul_comm := mul_comm'
  one_mul := one_mul'
  distrib := distrib'

end ZPRing

#print axioms ZPRing.trim_zero
#print axioms ZPRing.trim_of_peq
#print axioms ZPRing.T
#print axioms ZPRing.ext
#print axioms ZPRing.eqT
#print axioms ZPRing.nz
#print axioms ZPRing.cf_nz
#print axioms ZPRing.mul_congr_l
#print axioms ZPRing.cfA
#print axioms ZPRing.cfM
#print axioms ZPRing.cfN
#print axioms ZPRing.cf0
#print axioms ZPRing.mul_assoc'
#print axioms ZPRing.mul_comm'
#print axioms ZPRing.one_mul'
#print axioms ZPRing.distrib'
#print axioms ZPRing.polyR
