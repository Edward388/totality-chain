/-
  lib/ARSJ.lean — T46 shared library (G2567, for agent1 (Rankin–Selberg of the weight j + 1 and i + j + 1 CM forms, local)):
    rs_local      split p:  L(f_{ψ^j} × f_{ψ^{i+j}}) = L(ψ^{i+2j}) L(ψ^i, s − j) locally:
                  poly2 (W_{i+2j}) (p^{i+2j}) ∗ poly2 (p^j W_i) (p^{2j} p^i) inverts aJ_{i+2j}(p^·) ⋆ p^{j·} aJ_i(p^·)
    rs_linear     the linear coefficient of that Euler polynomial is −aJ_j(p) aJ_{i+j}(p)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASymNL
import lib.ALucasMul

namespace LibARSJ
open DetChain LibNewton LibCvAlg LibInt LibAVPoly LibAWeil LibHeckeS LibAJRec LibAHeckeJ LibARat
  LibGcd LibNormPiA LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum LibARec LibAPn LibFactorStrict
  LibASym3L LibASymNL LibALucasMul

/-- **Local Rankin–Selberg factorization of two Hecke character powers.** -/
theorem rs_local (k e : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) {p : Nat}
    (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp1 : 1 < p) (hpd : p ≠ e + 1) (x y : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (hπ : Nrm (e + 1) ((k + 2 : Nat) : Int) (x, y)) (i j n : Nat) :
    cv intR (fun t => cv intR (pr k e p (2 * x + y) 1 (i + j + j)).1 (pr k e p (2 * x + y) (powZ (p : Int) j) i).1 t)
      (fun t => cv intR (pr k e p (2 * x + y) 1 (i + j + j)).2 (pr k e p (2 * x + y) (powZ (p : Int) j) i).2 t) n
      = dl intR 1 n :=
  inv_prod _ _ _ _ (pr_inv k e h1 hp hn hpm hK hP hp1 hpd x y hxy hπ 1 (i + j + j))
    (pr_inv k e h1 hp hn hpm hK hP hp1 hpd x y hxy hπ (powZ (p : Int) j) i) n

/-- **Its linear coefficient is −a_j(p) a_{i+j}(p).** -/
theorem rs_linear (k e : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) {p : Nat}
    (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp1 : 1 < p) (hpd : p ≠ e + 1) (x y : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (hπ : Nrm (e + 1) ((k + 2 : Nat) : Int) (x, y)) (i j : Nat) :
    cv intR (pr k e p (2 * x + y) 1 (i + j + j)).1 (pr k e p (2 * x + y) (powZ (p : Int) j) i).1 1
      = -((aJ k e j p).1 * (aJ k e (i + j) p).1) := by
  rw [aJ_mul k e h1 hp hn hpm hK hP hp1 hpd x y hxy hπ i j,
    aJ_split k e (i + j + j) h1 hp hn hpm hK hP hp1 hpd x y hxy hπ, aJ_split k e i h1 hp hn hpm hK hP hp1 hpd x y hxy hπ]
  show cv intR (poly2 (1 * lucas (2 * x + y) (p : Int) (i + j + j)) (1 * 1 * powI (p : Int) (i + j + j)))
    (poly2 (powZ (p : Int) j * lucas (2 * x + y) (p : Int) i) (powZ (p : Int) j * powZ (p : Int) j * powI (p : Int) i)) 1 = _
  rw [(poly4_coeffs _ _ _ _).2.1]
  show _ = -(lucas (2 * x + y) (p : Int) (i + j + j) + powZ (p : Int) j * lucas (2 * x + y) (p : Int) i)
  generalize lucas (2 * x + y) (p : Int) (i + j + j) = A
  generalize powZ (p : Int) j * lucas (2 * x + y) (p : Int) i = B
  lib_int

end LibARSJ

#print axioms LibARSJ.rs_local
#print axioms LibARSJ.rs_linear
