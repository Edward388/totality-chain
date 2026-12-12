/-
  ym/R2a7GamE — T45, G56e-4b5 [T1] (R2a-7g): the moment constants Γ_k as univariate polynomial certificates in h.
  With U = (1 − h¹⁰)^{k+1} and the right side of R2a7GmI.momT at h₀ = h,
      RHS_k(h) = U·Σ_{j<10} (j+1)^k h^{j²} + h¹⁰⁰·bnd(1 − h¹⁰, Cs_k, 0),
  the expression gamE k G S cs evaluates to G·U − S·RHS_k(h) (eval_gamE, eval_rhsE), and
      gam   U > 0, U·Σ_{j<n} (j+1)^k h^{j²} ≤ RHS_k(h), 0 ≤ G·U − S·RHS_k(h)  ⇒  S·Σ_{j<n} (j+1)^k h^{j²} ≤ G
  (the certificate 0 ≤ gamE is one Bernstein cell on 0 ≤ (D + p)·h ≤ D, R2a7Cell.cell2 with n2 = 0).
  Lean 4 core only, no axioms.
-/
import ym.R2a7GmI
import ym.R2a7Cell
import ym.PHead

namespace R2a7GamE

open YMChain LibRing LinkIntegral SU2Char QBinom

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- Σ_{j<n} f j as an expression -/
def sumE (f : Nat → LibRing.E) : Nat → LibRing.E
  | 0 => .zero
  | n + 1 => .add (sumE f n) (f n)

theorem eval_sumE (ρ : Nat → R) (f : Nat → LibRing.E) (g : Nat → R) (hf : ∀ j, LibRing.eval K ρ (f j) = g j) :
    ∀ n, LibRing.eval K ρ (sumE f n) = sumN K g n
  | 0 => rfl
  | n + 1 => by
    show K.add (LibRing.eval K ρ (sumE f n)) (LibRing.eval K ρ (f n)) = K.add (sumN K g n) (g n)
    rw [eval_sumE ρ f g hf n, hf n]

/-- bnd(u, cs, a) as an expression (cs as natural numbers) -/
def bndE (u : LibRing.E) : List Nat → Nat → LibRing.E
  | [], _ => .zero
  | c :: r, a => .add (.mul (.const (Int.ofNat (MomentI.fct a))) (.mul (.const (Int.ofNat c)) (.pow u r.length)))
      (bndE u r (a + 1))

theorem len_map' : ∀ (l : List Nat), (l.map (cN K)).length = l.length
  | [] => rfl
  | _ :: r => by
    show (r.map (cN K)).length + 1 = r.length + 1
    rw [len_map' r]

theorem eval_bndE (ρ : Nat → R) (u : LibRing.E) :
    ∀ (cs : List Nat) (a : Nat), LibRing.eval K ρ (bndE u cs a) = R2aSum.bnd K (LibRing.eval K ρ u) (cs.map (cN K)) a
  | [], _ => rfl
  | c :: r, a => by
    show K.add (K.mul (cN K (MomentI.fct a)) (K.mul (cN K c) (LibRing.pw K (LibRing.eval K ρ u) r.length)))
        (LibRing.eval K ρ (bndE u r (a + 1)))
      = K.add (K.mul (cN K (MomentI.fct a)) (K.mul (cN K c) (pwR K (LibRing.eval K ρ u) (r.map (cN K)).length)))
        (R2aSum.bnd K (LibRing.eval K ρ u) (r.map (cN K)) (a + 1))
    rw [eval_bndE ρ u r (a + 1), PHead.pw_pwR, len_map' K r]

/-- 1 − h¹⁰ (var 0 = h) -/
def uE : LibRing.E := .add .one (.neg (.pow (.var 0) 10))

/-- U·Σ_{j<10} (j+1)^k h^{j²} + h¹⁰⁰·bnd(1 − h¹⁰, cs, 0) -/
def rhsE (k : Nat) (cs : List Nat) : LibRing.E :=
  .add (.mul (.pow uE (k + 1)) (sumE (fun j => .mul (.pow (.const (Int.ofNat (j + 1))) k) (.pow (.var 0) (j * j))) 10))
    (.mul (.pow (.var 0) (10 * 10)) (bndE uE cs 0))

/-- G·U − S·RHS_k -/
def gamE (k G S : Nat) (cs : List Nat) : LibRing.E :=
  .add (.mul (.const (Int.ofNat G)) (.pow uE (k + 1))) (.neg (.mul (.const (Int.ofNat S)) (rhsE k cs)))

theorem eval_uE (h : R) : LibRing.eval K (LibRing.asg K [h]) uE = K.add K.one (K.neg (pwR K h 10)) := by
  show K.add K.one (K.neg (LibRing.pw K h 10)) = _
  rw [PHead.pw_pwR]

theorem eval_rhsE (h : R) (k : Nat) (cs : List Nat) :
    LibRing.eval K (LibRing.asg K [h]) (rhsE k cs)
      = K.add (K.mul (pwR K (K.add K.one (K.neg (pwR K h 10))) (k + 1))
          (sumN K (fun j => K.mul (pwR K (cN K (j + 1)) k) (pwR K h (j * j))) 10))
        (K.mul (pwR K h (10 * 10)) (R2aSum.bnd K (K.add K.one (K.neg (pwR K h 10))) (cs.map (cN K)) 0)) := by
  have hs := eval_sumE K (LibRing.asg K [h]) (fun j => .mul (.pow (.const (Int.ofNat (j + 1))) k) (.pow (.var 0) (j * j)))
    (fun j => K.mul (pwR K (cN K (j + 1)) k) (pwR K h (j * j)))
    (fun j => by
      show K.mul (LibRing.pw K (cN K (j + 1)) k) (LibRing.pw K h (j * j)) = _
      rw [PHead.pw_pwR, PHead.pw_pwR]) 10
  have hb := eval_bndE K (LibRing.asg K [h]) uE cs 0
  show K.add (K.mul (LibRing.pw K (LibRing.eval K (LibRing.asg K [h]) uE) (k + 1))
      (LibRing.eval K (LibRing.asg K [h]) (sumE _ 10)))
      (K.mul (LibRing.pw K h (10 * 10)) (LibRing.eval K (LibRing.asg K [h]) (bndE uE cs 0))) = _
  rw [hs, hb, eval_uE K h, PHead.pw_pwR, PHead.pw_pwR]

theorem eval_gamE (h : R) (k G S : Nat) (cs : List Nat) :
    LibRing.eval K (LibRing.asg K [h]) (gamE k G S cs)
      = K.add (K.mul (cN K G) (pwR K (K.add K.one (K.neg (pwR K h 10))) (k + 1)))
          (K.neg (K.mul (cN K S) (LibRing.eval K (LibRing.asg K [h]) (rhsE k cs)))) := by
  show K.add (K.mul (cN K G) (LibRing.pw K (LibRing.eval K (LibRing.asg K [h]) uE) (k + 1)))
      (K.neg (K.mul (cN K S) (LibRing.eval K (LibRing.asg K [h]) (rhsE k cs)))) = _
  rw [eval_uE K h, PHead.pw_pwR]

theorem gam (h1 : O.le K.zero K.one) (h : R) (k G S n : Nat) (cs : List Nat)
    (hp : YMChain.Pos K O (pwR K (K.add K.one (K.neg (pwR K h 10))) (k + 1)))
    (hm : O.le (K.mul (pwR K (K.add K.one (K.neg (pwR K h 10))) (k + 1))
        (sumN K (fun j => K.mul (pwR K (cN K (j + 1)) k) (pwR K h (j * j))) n))
      (LibRing.eval K (LibRing.asg K [h]) (rhsE k cs)))
    (hc : O.le K.zero (LibRing.eval K (LibRing.asg K [h]) (gamE k G S cs))) :
    O.le (K.mul (cN K S) (sumN K (fun j => K.mul (pwR K (cN K (j + 1)) k) (pwR K h (j * j))) n)) (cN K G) := by
  rw [eval_gamE K h] at hc
  generalize LibRing.eval K (LibRing.asg K [h]) (rhsE k cs) = Q at hm hc
  generalize pwR K (K.add K.one (K.neg (pwR K h 10))) (k + 1) = U at hp hm hc
  generalize sumN K (fun j => K.mul (pwR K (cN K (j + 1)) k) (pwR K h (j * j))) n = M at hm ⊢
  have Snn : O.le K.zero (cN K S) := B2Box.cN_nn K O h1 S
  -- S·(U·M) ≤ S·Q
  have a1 : O.le (K.mul (cN K S) (K.mul U M)) (K.mul (cN K S) Q) := PolyMono.mul_le_left K O _ _ _ Snn hm
  -- S·Q ≤ G·U
  have a2 := O.add_le_add _ _ _ _ hc (O.le_refl (K.mul (cN K S) Q))
  have a3 : O.le (K.mul (cN K S) Q) (K.mul (cN K G) U) :=
    O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) (O.le_trans _ _ _ a2 (N0Close.le_eq K O _ _ (by lib_ring)))
  have a4 : O.le (K.mul (K.mul (cN K S) M) U) (K.mul (cN K G) U) :=
    O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) (O.le_trans _ _ _ a1 a3)
  exact O.pos_cancel _ _ U hp.1 hp.2 a4

end R2a7GamE

#print axioms R2a7GamE.eval_sumE
#print axioms R2a7GamE.len_map'
#print axioms R2a7GamE.eval_bndE
#print axioms R2a7GamE.eval_uE
#print axioms R2a7GamE.eval_rhsE
#print axioms R2a7GamE.eval_gamE
#print axioms R2a7GamE.gam
