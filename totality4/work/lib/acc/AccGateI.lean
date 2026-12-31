/-
  lib/acc/AccGateI.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, step B1 (C4)): layer gate polynomials in
  gate variables, modulo a prime p = k + 1 (before amplification). At a 0/1 point of the layer below, the balanced residue
  mod p of each gate polynomial is exactly the gate value (0 or 1).
    constI, varI, scI, mulI, powI, esymI    algebra of gate-variable polynomials (values: evalI_mulI, evalI_powI, evalI_esymI)
    modPeI k e ys    1 - Π_{i<e} (1 - e_{p^i}(ys)^(p-1))
    modPe_val        bmod p (modPeI at the point) = [p^e ∤ number of true gates in ys]   (Fermat + Lucas)
    notI_var, var_val    NOT gate and pass-through gate
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccEvalI
import lib.acc.AccEsymB
import lib.acc.AccLucasC

namespace LibAccGateI
open LibMod LibInt LibBinom LibZp LibAccMultilin LibAccFermatInd LibAccLucasB LibAccLucasC LibAccEsymB
open LibAccBMod LibAccEvalI

def constI (c : Int) : List (Int × List Nat) := [(c, [])]
def varI (y : Nat) : List (Int × List Nat) := [(1, [y])]

def scI (a : Int) : List (Int × List Nat) → List (Int × List Nat)
  | [] => []
  | (c, ms) :: r => (a * c, ms) :: scI a r

def mulC (c : Int) (ms : List Nat) : List (Int × List Nat) → List (Int × List Nat)
  | [] => []
  | (d, ns) :: s => (c * d, ms ++ ns) :: mulC c ms s

def mulI : List (Int × List Nat) → List (Int × List Nat) → List (Int × List Nat)
  | [], _ => []
  | (c, ms) :: r, s => mulC c ms s ++ mulI r s

def powI (r : List (Int × List Nat)) : Nat → List (Int × List Nat)
  | 0 => constI 1
  | d + 1 => mulI (powI r d) r

/-- e_k of the gate variables ys. -/
def esymI : List Nat → Nat → List (Int × List Nat)
  | [], k => match k with
    | 0 => constI 1
    | _ + 1 => []
  | y :: ys, k => match k with
    | 0 => constI 1
    | k + 1 => esymI ys (k + 1) ++ mulI (varI y) (esymI ys k)

def powInt (x : Int) : Nat → Int
  | 0 => 1
  | d + 1 => powInt x d * x

section
variable (v : Nat → Int)

theorem evalI_constI (c : Int) : evalI (constI c) v = c := by show c * 1 + 0 = c; lib_int

theorem evalI_varI (y : Nat) : evalI (varI y) v = v y := by show 1 * (v y * 1) + 0 = v y; lib_int

theorem evalI_app : ∀ r s : List (Int × List Nat), evalI (r ++ s) v = evalI r v + evalI s v
  | [], s => by show evalI s v = 0 + evalI s v; lib_int
  | (c, ms) :: r, s => by
    show c * monI v ms + evalI (r ++ s) v = c * monI v ms + evalI r v + evalI s v
    rw [evalI_app r s]; lib_int

theorem evalI_scI (a : Int) : ∀ r, evalI (scI a r) v = a * evalI r v
  | [] => by show (0 : Int) = a * 0; lib_int
  | (c, ms) :: r => by
    show a * c * monI v ms + evalI (scI a r) v = a * (c * monI v ms + evalI r v)
    rw [evalI_scI a r]; lib_int

theorem monI_app : ∀ ms ns : List Nat, monI v (ms ++ ns) = monI v ms * monI v ns
  | [], ns => by show monI v ns = 1 * monI v ns; lib_int
  | i :: is, ns => by
    show v i * monI v (is ++ ns) = v i * monI v is * monI v ns
    rw [monI_app is ns]; lib_int

theorem evalI_mulC (c : Int) (ms : List Nat) : ∀ s, evalI (mulC c ms s) v = c * monI v ms * evalI s v
  | [] => by show (0 : Int) = c * monI v ms * 0; lib_int
  | (d, ns) :: s => by
    show c * d * monI v (ms ++ ns) + evalI (mulC c ms s) v = c * monI v ms * (d * monI v ns + evalI s v)
    rw [monI_app, evalI_mulC c ms s]; lib_int

theorem evalI_mulI : ∀ r s, evalI (mulI r s) v = evalI r v * evalI s v
  | [], s => by show (0 : Int) = 0 * evalI s v; lib_int
  | (c, ms) :: r, s => by
    show evalI (mulC c ms s ++ mulI r s) v = (c * monI v ms + evalI r v) * evalI s v
    rw [evalI_app, evalI_mulC, evalI_mulI r s]; lib_int

theorem evalI_powI (r : List (Int × List Nat)) : ∀ d, evalI (powI r d) v = powInt (evalI r v) d
  | 0 => evalI_constI v 1
  | d + 1 => by
    show evalI (mulI (powI r d) r) v = powInt (evalI r v) d * evalI r v
    rw [evalI_mulI, evalI_powI r d]

end

theorem ofNat_pow (c : Nat) : ∀ d, Int.ofNat (c ^ d) = powInt (Int.ofNat c) d
  | 0 => rfl
  | d + 1 => by
    show Int.ofNat (c ^ d * c) = powInt (Int.ofNat c) d * Int.ofNat c
    rw [← ofNat_pow c d]; rfl

/-- 0/1 point given by a Boolean assignment of the gates below. -/
def vB (b : Nat → Bool) (i : Nat) : Int := Int.ofNat (bv (b i))

def lB (b : Nat → Bool) : List Nat → List Bool
  | [] => []
  | y :: ys => b y :: lB b ys

def bInt : Bool → Int
  | true => 1
  | false => 0

theorem vB01 (b : Nat → Bool) (i : Nat) : vB b i = 0 ∨ vB b i = 1 := by
  unfold vB; cases b i
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **e_k at a 0/1 point.** -/
theorem evalI_esymI (b : Nat → Bool) : ∀ (ys : List Nat) (k : Nat), evalI (esymI ys k) (vB b) = Int.ofNat (eB (lB b ys) k)
  | [], 0 => rfl
  | [], _ + 1 => rfl
  | _ :: _, 0 => rfl
  | y :: ys, k + 1 => by
    show evalI (esymI ys (k + 1) ++ mulI (varI y) (esymI ys k)) (vB b) =
      Int.ofNat (eB (lB b ys) (k + 1) + bv (b y) * eB (lB b ys) k)
    rw [evalI_app, evalI_mulI, evalI_varI, evalI_esymI b ys (k + 1), evalI_esymI b ys k]; rfl

theorem ofNat_bI : ∀ x : Bool, Int.ofNat (bI x) = bInt x
  | true => rfl
  | false => rfl

theorem cong_md (P a : Nat) : CongM (Int.ofNat P) (Int.ofNat a) (Int.ofNat (md P a)) :=
  ⟨Int.ofNat (dv P a), by
    show Int.ofNat a = Int.ofNat (md P a + P * dv P a)
    exact congrArg Int.ofNat ((spec P a).trans (Nat.add_comm _ _))⟩

/-- the factor 1 - e_{p^i}^(p-1), p = k + 1. -/
def factI (k : Nat) (ys : List Nat) (i : Nat) : List (Int × List Nat) :=
  constI 1 ++ scI (-1) (powI (esymI ys (pp (k + 1) i)) k)

def prodE (k : Nat) (ys : List Nat) : Nat → List (Int × List Nat)
  | 0 => constI 1
  | i + 1 => mulI (prodE k ys i) (factI k ys i)

/-- **The MOD p^e gate polynomial** (Beigel–Tarui Lemma 2.1, our convention [p^e ∤ c]). -/
def modPeI (k e : Nat) (ys : List Nat) : List (Int × List Nat) := constI 1 ++ scI (-1) (prodE k ys e)

/-- NOT gate. -/
def notI (r : List (Int × List Nat)) : List (Int × List Nat) := constI 1 ++ scI (-1) r

theorem bnot_or (a m : Bool) : bInt (!(a || m)) = bInt (!a) * (1 + -1 * bInt m) := by
  cases a <;> cases m <;> rfl

theorem one_sub_bnot (a : Bool) : 1 + -1 * bInt (!a) = bInt a := by cases a <;> rfl

section
variable {k : Nat} (hk : 1 ≤ k) (hp : Prime1 k)

include hk hp in
theorem fact_cong (ys : List Nat) (b : Nat → Bool) (i : Nat) :
    CongM (Int.ofNat (k + 1)) (evalI (factI k ys i) (vB b))
      (1 + -1 * bInt (modB (k + 1) (C (cntB (lB b ys)) (pp (k + 1) i)))) := by
  show CongM _ (evalI (constI 1 ++ scI (-1) (powI (esymI ys (pp (k + 1) i)) k)) (vB b)) _
  rw [evalI_app, evalI_constI, evalI_scI, evalI_powI, evalI_esymI, eB_count, ← ofNat_pow]
  have h1 := cong_md (k + 1) (C (cntB (lB b ys)) (pp (k + 1) i) ^ k)
  rw [fermat_ind hk hp, ofNat_bI] at h1
  exact cong_add (cong_refl _ 1) (cong_mul (cong_refl _ (-1)) h1)

include hk hp in
theorem prod_cong (ys : List Nat) (b : Nat → Bool) : ∀ e,
    CongM (Int.ofNat (k + 1)) (evalI (prodE k ys e) (vB b)) (bInt (!anyC (k + 1) e (cntB (lB b ys))))
  | 0 => by
    show CongM _ (evalI (constI 1) (vB b)) (bInt (!false))
    rw [evalI_constI]; exact cong_refl _ 1
  | e + 1 => by
    show CongM _ (evalI (mulI (prodE k ys e) (factI k ys e)) (vB b))
      (bInt (!(anyC (k + 1) e (cntB (lB b ys)) || modB (k + 1) (C (cntB (lB b ys)) (pp (k + 1) e)))))
    rw [evalI_mulI, bnot_or]
    exact cong_mul (prod_cong ys b e) (fact_cong hk hp ys b e)

include hk in
theorem bmod_bInt : ∀ x : Bool, bmod (k + 1) (bInt x) = bInt x
  | true => by
    show bmod (k + 1) (Int.ofNat 1) = Int.ofNat 1
    exact bmod_ofNat (Nat.succ_pos k) (Nat.succ_le_succ hk)
  | false => by
    show bmod (k + 1) (Int.ofNat 0) = Int.ofNat 0
    exact bmod_ofNat (Nat.succ_pos k) (Nat.zero_le _)

include hk hp in
/-- **MOD p^e gate value.** -/
theorem modPe_val (e : Nat) (ys : List Nat) (b : Nat → Bool) :
    bmod (k + 1) (evalI (modPeI k e ys) (vB b)) = bInt (modB (pp (k + 1) e) (cntB (lB b ys))) := by
  have hc : CongM (Int.ofNat (k + 1)) (evalI (modPeI k e ys) (vB b)) (bInt (modB (pp (k + 1) e) (cntB (lB b ys)))) := by
    rw [modB_pp_any hp, ← one_sub_bnot]
    show CongM _ (evalI (constI 1 ++ scI (-1) (prodE k ys e)) (vB b)) _
    rw [evalI_app, evalI_constI, evalI_scI]
    exact cong_add (cong_refl _ 1) (cong_mul (cong_refl _ (-1)) (prod_cong hk hp ys b e))
  match hc with
  | ⟨t, ht⟩ => rw [ht, bmod_add_mul (Nat.succ_pos k), bmod_bInt hk]

include hk in
/-- **NOT gate value.** -/
theorem notI_var (y : Nat) (b : Nat → Bool) : bmod (k + 1) (evalI (notI (varI y)) (vB b)) = bInt (!b y) := by
  have e : evalI (notI (varI y)) (vB b) = bInt (!b y) := by
    show evalI (constI 1 ++ scI (-1) (varI y)) (vB b) = _
    rw [evalI_app, evalI_constI, evalI_scI, evalI_varI]; unfold vB; cases b y <;> rfl
  rw [e, bmod_bInt hk]

include hk in
/-- **Pass-through gate value.** -/
theorem var_val (y : Nat) (b : Nat → Bool) : bmod (k + 1) (evalI (varI y) (vB b)) = bInt (b y) := by
  have e : evalI (varI y) (vB b) = bInt (b y) := by
    rw [evalI_varI]; unfold vB; cases b y <;> rfl
  rw [e, bmod_bInt hk]

end

end LibAccGateI

#print axioms LibAccGateI.evalI_mulI
#print axioms LibAccGateI.evalI_powI
#print axioms LibAccGateI.evalI_esymI
#print axioms LibAccGateI.prod_cong
#print axioms LibAccGateI.modPe_val
#print axioms LibAccGateI.notI_var
#print axioms LibAccGateI.var_val

#print axioms LibAccGateI.evalI_constI
#print axioms LibAccGateI.evalI_varI
#print axioms LibAccGateI.evalI_app
#print axioms LibAccGateI.evalI_scI
#print axioms LibAccGateI.monI_app
#print axioms LibAccGateI.evalI_mulC
#print axioms LibAccGateI.ofNat_pow
#print axioms LibAccGateI.vB01
#print axioms LibAccGateI.ofNat_bI
#print axioms LibAccGateI.cong_md
#print axioms LibAccGateI.bnot_or
#print axioms LibAccGateI.one_sub_bnot
#print axioms LibAccGateI.fact_cong
#print axioms LibAccGateI.bmod_bInt
