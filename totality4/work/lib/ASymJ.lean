/-
  lib/ASymJ.lean — T46 shared library (G2525–G2527, for agent1 (Sym^k functoriality of CM forms, coefficient level)):
    symS          symS 0 = 1, symS 1 = W₁, symS (n+2) = W_{n+2} + p symS n      (W = Lucas traces)
    v_symS        V_n = symS n                     (Sym^n = ⊕_i ψ^{n−2i} ⊗ |·|^i, traces)
    symJ          the same with W_j replaced by the ψ^j coefficient aJ_j(p)
    aZ_symJ       split p:  aZ(p^n) = symJ n        (coefficients of Sym^n f_ψ from those of f_{ψ^j})
    sym3_factor   (1 − W₃X + p³X²)(1 − pW₁X + p³X²) = 1 − V₃X + (2p³ + pW₁W₃)X² − p³V₃X³ + p⁶X⁴
                  (the Sym³ Euler factor splits as ψ³ times ψ|·|; coefficient form)
    sym3_inert    q inert: aZ-side V₃(0, q) = 0 and aJ₃(q) = aJ₁(q) = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AJRec

namespace LibASymJ
open LibInt LibGcd LibNormPiA LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum LibARat LibARec
  LibAVPoly LibHeckeS LibASymCM LibAHeckeJ LibFactorStrict

def symS (t p : Int) : Nat → Int
  | 0 => 1
  | 1 => lucas t p 1
  | n + 2 => lucas t p (n + 2) + p * symS t p n

theorem v_symS (t p : Int) : ∀ n, V t p n = symS t p n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    rw [sym_split, v_symS t p n]
    rfl

def symJ (k e p : Nat) : Nat → Int
  | 0 => 1
  | 1 => (aJ k e 1 p).1
  | n + 2 => (aJ k e (n + 2) p).1 + (p : Int) * symJ k e p n

/-- **Sym^n of the CM form from the ψ^j forms** (split p). -/
theorem aZ_symJ (k e : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) {p : Nat}
    (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp1 : 1 < p) (hpd : p ≠ e + 1) (x y : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (hπ : Nrm (e + 1) ((k + 2 : Nat) : Int) (x, y)) :
    ∀ n, aZ k e (pN p n) = symJ k e p n := by
  have hv := aZ_pow k e h1 hp hn hpm hK hP hp1 hpd x y hxy hπ
  have ea : aZ k e p = 2 * x + y := congrArg Prod.fst (a_split k e h1 hp hn hpm hK hP hp1 hpd x y hxy hπ)
  have hJ : ∀ j, (aJ k e j p).1 = lucas (2 * x + y) (p : Int) j := fun j => by
    rw [aJ_split k e j h1 hp hn hpm hK hP hp1 hpd x y hxy hπ]
  have key : ∀ n, symS (2 * x + y) (p : Int) n = symJ k e p n := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      match n, ih with
      | 0, _ => rfl
      | 1, _ => show lucas _ _ 1 = (aJ k e 1 p).1; rw [hJ]
      | n + 2, ih =>
        show lucas _ _ (n + 2) + (p : Int) * symS _ _ n = (aJ k e (n + 2) p).1 + (p : Int) * symJ k e p n
        rw [hJ, ih n (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_succ _))]
  intro n
  rw [hv n, ea, v_symS, key]

/-- **The Sym³ Euler factor of a CM form splits** (coefficient identity). -/
theorem sym3_factor (t p : Int) :
    let W1 := lucas t p 1
    let W3 := lucas t p 3
    let p3 := p * p * p
    (1 : Int) = 1 ∧
    -(W3 + p * W1) = -V t p 3 ∧
    p3 + p3 + W3 * (p * W1) = 2 * p3 + p * W1 * W3 ∧
    -(W3 * p3 + p3 * (p * W1)) = -(p3 * V t p 3) ∧
    p3 * p3 = p * p * p * (p * p * p) := by
  refine ⟨rfl, ?_, ?_, ?_, rfl⟩
  · rw [sym3_split]
  · show _ = _; lib_int
  · show -(lucas t p 3 * (p * p * p) + p * p * p * (p * lucas t p 1)) = -(p * p * p * V t p 3)
    rw [sym3_split]
    generalize lucas t p 3 = A
    generalize lucas t p 1 = B
    lib_int

/-- **Sym³ at an inert prime.** -/
theorem sym3_inert (k e : Nat) (q : Nat) (h1 : 1 < q) (hI : Inert ((k + 2 : Nat) : Int) q) :
    V (aZ k e q) (q : Int) 3 = 0 ∧ aJ k e 3 q = (0, 0) ∧ aJ k e 1 q = (0, 0) := by
  refine ⟨?_, aJ_inert k e 3 q h1 hI, aJ_inert k e 1 q h1 hI⟩
  rw [aZ_inert k e q h1 hI]
  show 0 * (0 * 0 - (q : Int) * 1) - (q : Int) * 0 = 0
  lib_int

end LibASymJ

#print axioms LibASymJ.v_symS
#print axioms LibASymJ.aZ_symJ
#print axioms LibASymJ.sym3_factor
#print axioms LibASymJ.sym3_inert
