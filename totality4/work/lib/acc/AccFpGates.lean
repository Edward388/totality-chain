/-
  lib/acc/AccFpGates.lean — T46 shared library, P vs NP cell 5' (round 253, route (ii) for a general prime p): the
  degrees of the exact MOD p gate and of the OR approximation modulo p. For a prime p = k + 1 = 2h − 1 and children
  of degree ≤ d modulo p (AllDegTp): the MOD p gate on their values has degree d·k (degTp_modp: it is
  (Σ children)^k mod p, AccFpGate.ind_p), one round a·v has degree d (degTp_dotB), and the OR approximation orRp with
  t rounds has degree t·(d·k) (degTp_orp: 1 − Π (1 + k (a·v)^k), AccFpOr.prod_ind).
    nT, sumV_nT, cast_pow, cm_md, i3_b2n, AllDegTp, degTp_sumV, degTp_modp, degTp_dotB, degTp_prodP, degTp_orp
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFpDeg
import lib.acc.AccFpOr

namespace LibAccFpGates
open LibMod LibAccRSCount LibAccF3Deg LibAccF3Gate LibAccFpDeg LibAccFpGate LibAccFpOr LibAccMod9 LibAccEwOrT

/-- number of true entries. -/
def nT : List Bool → Nat
  | [] => 0
  | b :: v => b2n b + nT v

theorem i3_b2n (b : Bool) : i3 b = ((b2n b : Nat) : Int) := by cases b <;> rfl

theorem sumV_nT : ∀ v : List Bool, sumV v = ((nT v : Nat) : Int)
  | [] => rfl
  | b :: v => by
    show i3 b + sumV v = ((b2n b + nT v : Nat) : Int)
    rw [sumV_nT v, i3_b2n, Int.natCast_add]

theorem cast_pow (n : Nat) : ∀ k, powI ((n : Nat) : Int) k = ((n ^ k : Nat) : Int)
  | 0 => rfl
  | k + 1 => by
    show powI (n : Int) k * (n : Int) = ((n ^ k * n : Nat) : Int)
    rw [cast_pow n k, Int.natCast_mul]

theorem cm_md (p N : Nat) : CongM (p : Int) (N : Int) ((md p N : Nat) : Int) := by
  have s := spec p N
  refine ⟨((dv p N : Nat) : Int), ?_⟩
  have e : (N : Int) = (p : Int) * ((dv p N : Nat) : Int) + ((md p N : Nat) : Int) := by
    have := congrArg (fun z : Nat => (z : Int)) s
    simp only [Int.natCast_add, Int.natCast_mul] at this
    exact this
  rw [e]; generalize ((dv p N : Nat) : Int) = q; generalize ((md p N : Nat) : Int) = r; lib_int

def AllDegTp (p : Int) (ell d : Nat) : List (List Bool → Bool) → Prop
  | [] => True
  | g :: gs => DegTp p ell d (fun y => i3 (g y)) ∧ AllDegTp p ell d gs

theorem degTp_eqd {p : Int} {ell d d' : Nat} {g : List Bool → Int} (e : d = d') (h : DegTp p ell d g) : DegTp p ell d' g :=
  e ▸ h

theorem degTp_sumV (p : Int) (ell d : Nat) : ∀ gs : List (List Bool → Bool), AllDegTp p ell d gs →
    DegTp p ell d (fun y => sumV (vals gs y))
  | [], _ => degTp_eqd (Nat.zero_add d) (degTp_mono (degTp_const p ell 0) d)
  | _ :: gs, h => degTp_add h.1 (degTp_sumV p ell d gs h.2)

/-- **The exact MOD p gate has degree d·k.** -/
theorem degTp_modp (k : Nat) (hk : 1 ≤ k) (hq : LibZp.Prime1 k) (ell d : Nat) (gs : List (List Bool → Bool))
    (h : AllDegTp ((k + 1 : Nat) : Int) ell d gs) :
    DegTp ((k + 1 : Nat) : Int) ell (d * k) (fun y => i3 (nzN (md (k + 1) (nT (vals gs y))))) := by
  have hs := degTp_pow (degTp_sumV _ ell d gs h) k
  refine degTp_ext (fun y _ => ?_) hs
  show CongM _ (powI (sumV (vals gs y)) k) (i3 (nzN (md (k + 1) (nT (vals gs y)))))
  rw [sumV_nT, cast_pow, i3_b2n, ← ind_p k hk hq]
  exact cm_md (k + 1) _

/-- **One round a·v has degree d.** -/
theorem degTp_dotB (p : Int) (ell d : Nat) : ∀ (gs : List (List Bool → Bool)) (a : List Nat), AllDegTp p ell d gs →
    DegTp p ell d (fun y => ((dotB (vals gs y) a : Nat) : Int))
  | [], _, _ => degTp_eqd (Nat.zero_add d) (degTp_mono (degTp_const p ell 0) d)
  | g :: gs, a, h => by
    have h1 := degTp_eqd (Nat.zero_add d) (degTp_mul (degTp_const p ell ((hd a : Nat) : Int)) h.1)
    have h2 := degTp_dotB p ell d gs (tl a) h.2
    refine degTp_ext (fun y _ => ?_) (degTp_add h1 h2)
    show CongM p (((hd a : Nat) : Int) * i3 (g y) + ((dotB (vals gs y) (tl a) : Nat) : Int))
      ((cond (g y) (hd a) 0 + dotB (vals gs y) (tl a) : Nat) : Int)
    rw [Int.natCast_add]
    cases g y with
    | false => exact ⟨0, by show ((hd a : Nat) : Int) * 0 + _ - ((0 : Int) + _) = p * 0; lib_int⟩
    | true => exact ⟨0, by show ((hd a : Nat) : Int) * 1 + _ - (((hd a : Nat) : Int) + _) = p * 0; lib_int⟩

theorem degTp_prodP (k : Nat) (ell d : Nat) (gs : List (List Bool → Bool)) (h : AllDegTp ((k + 1 : Nat) : Int) ell d gs) :
    ∀ τ : List (List Nat), DegTp ((k + 1 : Nat) : Int) ell ((d * k) * τ.length) (fun y => ((prodP k τ (vals gs y) : Nat) : Int))
  | [] => degTp_const _ ell 1
  | a :: τ => by
    have hd := degTp_pow (degTp_dotB _ ell d gs a h) k
    have hf : DegTp ((k + 1 : Nat) : Int) ell (d * k) (fun y => ((1 + k * dotB (vals gs y) a ^ k : Nat) : Int)) := by
      have hn := degTp_eqd (Nat.zero_add _) (degTp_mul (degTp_const _ ell ((k : Nat) : Int)) hd)
      have hc := degTp_eqd (Nat.zero_add (d * k)) (degTp_mono (degTp_const ((k + 1 : Nat) : Int) ell 1) (d * k))
      refine degTp_ext (fun y _ => ?_) (degTp_add hc hn)
      show CongM _ (1 + ((k : Nat) : Int) * powI ((dotB (vals gs y) a : Nat) : Int) k) ((1 + k * dotB (vals gs y) a ^ k : Nat) : Int)
      have e : ((1 + k * dotB (vals gs y) a ^ k : Nat) : Int) = 1 + ((k : Nat) : Int) * ((dotB (vals gs y) a ^ k : Nat) : Int) := by
        rw [Int.natCast_add, Int.natCast_mul]; rfl
      rw [cast_pow, e]
      exact cm_refl _ _
    have hm := degTp_mul hf (degTp_prodP k ell d gs h τ)
    refine degTp_eqd (show d * k + d * k * τ.length = d * k * (τ.length + 1) by lib_nat) (degTp_ext (fun y _ => ?_) hm)
    show CongM _ (((1 + k * dotB (vals gs y) a ^ k : Nat) : Int) * ((prodP k τ (vals gs y) : Nat) : Int))
      (((1 + k * dotB (vals gs y) a ^ k) * prodP k τ (vals gs y) : Nat) : Int)
    rw [Int.natCast_mul]; exact cm_refl _ _

/-- **The OR approximation modulo p has degree t·(d·k).** -/
theorem degTp_orp (k : Nat) (hk : 1 ≤ k) (hq : LibZp.Prime1 k) (ell d : Nat) (gs : List (List Bool → Bool))
    (h : AllDegTp ((k + 1 : Nat) : Int) ell d gs) (τ : List (List Nat)) :
    DegTp ((k + 1 : Nat) : Int) ell ((d * k) * τ.length) (fun y => i3 (orRp (k + 1) τ (vals gs y))) := by
  have hp := degTp_prodP k ell d gs h τ
  have hn := degTp_eqd (Nat.zero_add _) (degTp_mul (degTp_const _ ell (-1)) hp)
  have hc := degTp_eqd (Nat.zero_add _) (degTp_mono (degTp_const ((k + 1 : Nat) : Int) ell 1) ((d * k) * τ.length))
  refine degTp_ext (fun y _ => ?_) (degTp_add hc hn)
  show CongM _ (1 + -1 * ((prodP k τ (vals gs y) : Nat) : Int)) (i3 (orRp (k + 1) τ (vals gs y)))
  have c1 := cm_md (k + 1) (prodP k τ (vals gs y))
  rw [prod_ind k hk hq] at c1
  have c2 : CongM ((k + 1 : Nat) : Int) (1 + -1 * ((prodP k τ (vals gs y) : Nat) : Int))
      (1 + -1 * ((ib (!orRp (k + 1) τ (vals gs y)) : Nat) : Int)) :=
    cm_add (cm_refl _ 1) (cm_mul (cm_refl _ (-1)) c1)
  refine cm_trans c2 ?_
  cases orRp (k + 1) τ (vals gs y) with
  | false => exact ⟨0, by show (1 : Int) + -1 * (1 : Int) - 0 = _ * 0; lib_int⟩
  | true => exact ⟨0, by show (1 : Int) + -1 * (0 : Int) - 1 = _ * 0; lib_int⟩

end LibAccFpGates

#print axioms LibAccFpGates.i3_b2n
#print axioms LibAccFpGates.sumV_nT
#print axioms LibAccFpGates.cast_pow
#print axioms LibAccFpGates.cm_md
#print axioms LibAccFpGates.degTp_eqd
#print axioms LibAccFpGates.degTp_sumV
#print axioms LibAccFpGates.degTp_modp
#print axioms LibAccFpGates.degTp_dotB
#print axioms LibAccFpGates.degTp_prodP
#print axioms LibAccFpGates.degTp_orp
