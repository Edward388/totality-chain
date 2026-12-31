/-
  lib/ASym3G.lean — T46 shared library (G2570, for agent1 (L(Sym³ f) = L(ψ³) L(ψ, s − 1) as Dirichlet series)):
    aJ_mult_int     MultJStmt ⇒ n ↦ aJ_j(n) is multiplicative (LibDirConv.Mult over intR)
    naZ_mult        MultStmt ⇒ n ↦ n·aZ(n) is multiplicative
    sym3c           c = aJ₃ ⋆ (n·aZ(n))   (Dirichlet convolution: the coefficients of L(ψ³) L(ψ, s − 1))
    sym3c_mult      c is multiplicative
    powZ_nat        powZ p j = p^j
    sym3c_pow       c(p^m) = (aJ₃(p^·) ∗ p^·aZ(p^·))_m
    sym3_global_split / sym3_global_inert   at every split / inert prime the Sym³ Euler polynomial inverts c(p^·):
                    c is the Dirichlet series of Sym³ f, with the Sym³ Euler factors
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASym3Q
import lib.DirConvPow
import lib.AMult

namespace LibASym3G
open DetChain LibNewton LibCvAlg LibInt LibAVPoly LibAWeil LibHeckeS LibAJRec LibAHeckeJ LibARat
  LibGcd LibNormPiA LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum LibARec LibAPn LibFactorStrict
  LibASym3L LibASym3Q LibInertA LibPiDvd LibDirConv LibDirConvPow LibAJMult2 LibAMult

theorem aJ_mult_int (k e j : Nat) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (hM : MultJStmt k e j) :
    Mult intR (fun n => (aJ k e j n).1) := fun a b ha _ hc => by
  have h := hM a b ha hc
  show (aJ k e j (a * b)).1 = (aJ k e j a).1 * (aJ k e j b).1
  rw [h]
  show mulA _ (aJ k e j a).1 (aJ k e j a).2 (aJ k e j b).1 (aJ k e j b).2 = _
  rw [aJ_rat k e j hK a, aJ_rat k e j hK b]
  unfold mulA
  generalize (aJ k e j a).1 = A
  generalize (aJ k e j b).1 = B
  generalize ((k + 2 : Nat) : Int) = K
  lib_int

theorem naZ_mult (k e : Nat) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (hM : MultStmt k e) :
    Mult intR (fun n => (n : Int) * aZ k e n) := fun a b ha _ hc => by
  show ((a * b : Nat) : Int) * aZ k e (a * b) = ((a : Int) * aZ k e a) * ((b : Int) * aZ k e b)
  rw [aZ_mult k e hK hM a b ha hc]
  show (a : Int) * (b : Int) * (aZ k e a * aZ k e b) = _
  generalize aZ k e a = A
  generalize aZ k e b = B
  generalize (a : Int) = X
  generalize (b : Int) = Y
  lib_int

def sym3c (k e : Nat) : Nat → Int := dconv intR (fun n => (aJ k e 3 n).1) (fun n => (n : Int) * aZ k e n)

theorem sym3c_mult (k e : Nat) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    (hM : MultStmt k e) (hM3 : MultJStmt k e 3) : Mult intR (sym3c k e) := fun a b ha hb hc =>
  dconv_mult intR _ _ (aJ_mult_int k e 3 hK hM3) (naZ_mult k e hK hM) a b ha hb hc

theorem powZ_nat (p : Nat) : ∀ j, powZ (p : Int) j = ((p ^ j : Nat) : Int)
  | 0 => rfl
  | j + 1 => by
    show (p : Int) * powZ (p : Int) j = ((p ^ j * p : Nat) : Int)
    rw [powZ_nat p j]
    show _ = ((p ^ j : Nat) : Int) * (p : Int)
    lib_int

theorem sym3c_pow (k e : Nat) {p : Nat} (hp : LibPrimePow.Prime p) (m : Nat) :
    sym3c k e (p ^ m) = cv intR (fun i => (aJ k e 3 (pN p i)).1) (fun i => powZ (p : Int) i * aZ k e (pN p i)) m := by
  unfold sym3c
  rw [dconv_pow intR hp]
  exact cv_ext intR m _ _ _ _ (fun i => by show (aJ k e 3 (p ^ i)).1 = _; rw [pN_pow])
    (fun i => by show ((p ^ i : Nat) : Int) * aZ k e (p ^ i) = _; rw [pN_pow, powZ_nat])

/-- **Global Sym³: Euler factor at a split prime.** -/
theorem sym3_global_split (k e : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) {p : Nat}
    (hpP : LibPrimePow.Prime p) (hpd : p ≠ e + 1) (x y : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (hπ : Nrm (e + 1) ((k + 2 : Nat) : Int) (x, y)) (n : Nat) :
    cv intR (fun i => cv intR (poly2 (lucas (2 * x + y) (p : Int) 3) (powI (p : Int) 3))
        (poly2 ((p : Int) * aZ k e p) ((p : Int) * (p : Int) * (p : Int))) i)
      (fun m => sym3c k e (p ^ m)) n = dl intR 1 n := by
  rw [cv_ext intR n _ _ (fun m => sym3c k e (p ^ m))
    (fun i => cv intR (fun m => (aJ k e 3 (pN p m)).1) (fun m => powZ (p : Int) m * aZ k e (pN p m)) i)
    (fun _ => rfl) (fun m => sym3c_pow k e hpP m)]
  exact sym3_local k e h1 hp hn hpm hK hpP.2 hpP.1 hpd x y hxy hπ n

/-- **Global Sym³: Euler factor at an inert prime.** -/
theorem sym3_global_inert (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    {q : Nat} (hqP : LibPrimePow.Prime q) (hI : Inert ((k + 2 : Nat) : Int) q) (hqd : ¬ IDv ((e + 1 : Nat) : Int) (q : Int))
    (hneg : aZ k e (q * q) = -(q : Int)) (n : Nat) :
    cv intR (fun i => cv intR (poly2 0 ((q : Int) * (q : Int) * (q : Int))) (poly2 0 ((q : Int) * (q : Int) * (q : Int))) i)
      (fun m => sym3c k e (q ^ m)) n = dl intR 1 n := by
  rw [cv_ext intR n _ _ (fun m => sym3c k e (q ^ m))
    (fun i => cv intR (fun m => (aJ k e 3 (pN q m)).1) (fun m => powZ (q : Int) m * aZ k e (pN q m)) i)
    (fun _ => rfl) (fun m => sym3c_pow k e hqP m)]
  exact sym3_inert_local k e h1d hp hn hpm hK q hqP.1 hI hqd hneg n

theorem sym3c_mult7 : Mult intR (sym3c 0 6) := sym3c_mult 0 6 rfl amult7 (amultJ7 3)
theorem sym3c_mult163 : Mult intR (sym3c 39 162) := sym3c_mult 39 162 rfl amult163 (amultJ163 3)

end LibASym3G

#print axioms LibASym3G.aJ_mult_int
#print axioms LibASym3G.naZ_mult
#print axioms LibASym3G.sym3c_mult
#print axioms LibASym3G.sym3c_pow
#print axioms LibASym3G.sym3_global_split
#print axioms LibASym3G.sym3_global_inert
#print axioms LibASym3G.sym3c_mult7
#print axioms LibASym3G.sym3c_mult163

#print axioms LibASym3G.powZ_nat
