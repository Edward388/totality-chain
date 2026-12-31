/-
  lib/ASymNG.lean — T46 shared library (G2571, for agent1 (L(Sym^{2r+1} f) = Π_i L(ψ^{2r+1−2i}, s − i) as Dirichlet series)):
    powZ_mul, powZ_comm      (ab)^i = a^i b^i,  (a^m)^i = (a^i)^m
    comp, comp_mult          n ↦ n^i aJ_j(n) is multiplicative
    gOf, gOf_mult            the iterated Dirichlet convolution ⋆_{i ≤ r} n^i aJ_{2r+1−2i}(n): the coefficients of
                             Π_i L(ψ^{2r+1−2i}, s − i); multiplicative
    gOf_split_pow            at a split p its prime power values are the local series of lib/ASymNL.compsO
    compsOQp, gOf_inert_pow  the same at an inert q (scale q^i)
    symO_global_split, symO_global_inert   every split / inert Euler factor of gOf is the Sym^{2r+1} Euler factor
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASymNQ
import lib.ASym3G

namespace LibASymNG
open DetChain LibNewton LibCvAlg LibInt LibAVPoly LibAWeil LibHeckeS LibAJRec LibAHeckeJ LibARat
  LibGcd LibNormPiA LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum LibARec LibAPn LibFactorStrict
  LibASym3L LibASym2L LibASymNL LibASymNQ LibASym3G LibInertA LibDirConv LibDirConvPow LibAJMult2 LibAMult

theorem powZ_mul (a b : Int) : ∀ i, powZ (a * b) i = powZ a i * powZ b i
  | 0 => by show (1 : Int) = 1 * 1; lib_int
  | i + 1 => by
    show a * b * powZ (a * b) i = a * powZ a i * (b * powZ b i)
    rw [powZ_mul a b i]
    generalize powZ a i = A
    generalize powZ b i = B
    lib_int

theorem powZ_comm (a : Int) (m : Nat) : ∀ i, powZ (powZ a m) i = powZ (powZ a i) m
  | 0 => by
    show (1 : Int) = powZ 1 m
    induction m with
    | zero => rfl
    | succ m ih => show (1 : Int) = 1 * powZ 1 m; rw [← ih]; lib_int
  | i + 1 => by
    show powZ a m * powZ (powZ a m) i = powZ (a * powZ a i) m
    rw [powZ_comm a m i, powZ_mul]

def comp (k e i j : Nat) (n : Nat) : Int := powZ (n : Int) i * (aJ k e j n).1

theorem comp_mult (k e i j : Nat) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (hM : MultJStmt k e j) :
    Mult intR (comp k e i j) := fun a b ha hb hc => by
  have h := aJ_mult_int k e j hK hM a b ha hb hc
  show powZ ((a * b : Nat) : Int) i * (aJ k e j (a * b)).1 = (powZ (a : Int) i * (aJ k e j a).1) * (powZ (b : Int) i * (aJ k e j b).1)
  have h' : (aJ k e j (a * b)).1 = (aJ k e j a).1 * (aJ k e j b).1 := h
  rw [h', show ((a * b : Nat) : Int) = (a : Int) * (b : Int) from rfl, powZ_mul]
  generalize powZ (a : Int) i = A
  generalize powZ (b : Int) i = B
  generalize (aJ k e j a).1 = C
  generalize (aJ k e j b).1 = D
  lib_int

def gOf (k e : Nat) : Nat → Nat → Nat → Int
  | i, 0 => comp k e i 1
  | i, r + 1 => dconv intR (comp k e i (2 * (r + 1) + 1)) (gOf k e (i + 1) r)

theorem gOf_mult (k e : Nat) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (hM : ∀ j, MultJStmt k e j) :
    ∀ r i, Mult intR (gOf k e i r)
  | 0, i => comp_mult k e i 1 hK (hM 1)
  | r + 1, i => fun a b ha hb hc =>
    dconv_mult intR _ _ (comp_mult k e i _ hK (hM _)) (gOf_mult k e hK hM r (i + 1)) a b ha hb hc

theorem comp_pow (k e i j : Nat) (p : Nat) (c : Int) (hc : c = powZ (p : Int) i) (m : Nat) :
    comp k e i j (p ^ m) = powZ c m * (aJ k e j (pN p m)).1 := by
  show powZ ((p ^ m : Nat) : Int) i * (aJ k e j (p ^ m)).1 = _
  rw [← powZ_nat, hc, powZ_comm, pN_pow]

theorem gOf_split_pow (k e : Nat) {p : Nat} (hp : LibPrimePow.Prime p) (T : Int) :
    ∀ r i (c : Int), c = powZ (p : Int) i → ∀ m, gOf k e i r (p ^ m) = prodS (compsO k e p T c r) m
  | 0, i, c, hc, m => by
    show comp k e i 1 (p ^ m) = _
    rw [comp_pow k e i 1 p c hc m]
    show _ = cv intR (fun m => powZ c m * (aJ k e 1 (pN p m)).1) (dl intR 1) m
    rw [cv_dl_r]
    generalize powZ c m * (aJ k e 1 (pN p m)).1 = A
    show A = A * 1
    lib_int
  | r + 1, i, c, hc, m => by
    show dconv intR _ _ (p ^ m) = cv intR (fun m => powZ c m * (aJ k e (2 * (r + 1) + 1) (pN p m)).1)
      (prodS (compsO k e p T (c * (p : Int)) r)) m
    rw [dconv_pow intR hp]
    exact cv_ext intR m _ _ _ _ (fun t => comp_pow k e i _ p c hc t)
      (fun t => gOf_split_pow k e hp T r (i + 1) (c * (p : Int))
        (by rw [hc]; show _ = (p : Int) * powZ (p : Int) i; generalize powZ (p : Int) i = P; lib_int) t)

/-- **Global Sym^{2r+1} at a split prime.** -/
theorem symO_global_split (k e : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) {p : Nat}
    (hpP : LibPrimePow.Prime p) (hpd : p ≠ e + 1) (x y : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (hπ : Nrm (e + 1) ((k + 2 : Nat) : Int) (x, y)) (r n : Nat) :
    cv intR (prodF (compsO k e p (2 * x + y) 1 r)) (fun m => gOf k e 0 r (p ^ m)) n = dl intR 1 n := by
  rw [cv_ext intR n _ _ _ (prodS (compsO k e p (2 * x + y) 1 r)) (fun _ => rfl)
    (fun m => gOf_split_pow k e hpP (2 * x + y) r 0 1 rfl m)]
  exact symN_odd k e h1 hp hn hpm hK hpP.2 hpP.1 hpd x y hxy hπ r 1 n

section inert
variable (k e : Nat) (q : Nat)

def compsOQp : Int → Nat → List Pair
  | c, 0 => [prQ k e q c 1]
  | c, r + 1 => prQ k e q c (2 * (r + 1) + 1) :: compsOQp (c * (q : Int)) r

end inert

theorem gOf_inert_pow (k e : Nat) {q : Nat} (hq : LibPrimePow.Prime q) :
    ∀ r i (c : Int), c = powZ (q : Int) i → ∀ m, gOf k e i r (q ^ m) = prodS (compsOQp k e q c r) m
  | 0, i, c, hc, m => by
    show comp k e i 1 (q ^ m) = _
    rw [comp_pow k e i 1 q c hc m]
    show _ = cv intR (fun m => powZ c m * (aJ k e 1 (pN q m)).1) (dl intR 1) m
    rw [cv_dl_r]
    generalize powZ c m * (aJ k e 1 (pN q m)).1 = A
    show A = A * 1
    lib_int
  | r + 1, i, c, hc, m => by
    show dconv intR _ _ (q ^ m) = cv intR (fun m => powZ c m * (aJ k e (2 * (r + 1) + 1) (pN q m)).1)
      (prodS (compsOQp k e q (c * (q : Int)) r)) m
    rw [dconv_pow intR hq]
    exact cv_ext intR m _ _ _ _ (fun t => comp_pow k e i _ q c hc t)
      (fun t => gOf_inert_pow k e hq r (i + 1) (c * (q : Int))
        (by rw [hc]; show _ = (q : Int) * powZ (q : Int) i; generalize powZ (q : Int) i = P; lib_int) t)

/-- **Global Sym^{2r+1} at an inert prime.** -/
theorem symO_global_inert (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    {q : Nat} (hqP : LibPrimePow.Prime q) (hI : Inert ((k + 2 : Nat) : Int) q) (hqd : ¬ IDv ((e + 1 : Nat) : Int) (q : Int))
    (hneg : aZ k e (q * q) = -(q : Int)) (r n : Nat) :
    cv intR (prodF (compsOQp k e q 1 r)) (fun m => gOf k e 0 r (q ^ m)) n = dl intR 1 n := by
  rw [cv_ext intR n _ _ _ (prodS (compsOQp k e q 1 r)) (fun _ => rfl) (fun m => gOf_inert_pow k e hqP r 0 1 rfl m)]
  have hall : ∀ r c, AllInv (compsOQp k e q c r) := by
    intro r
    induction r with
    | zero => intro c; exact ⟨prQ_inv k e h1d hp hn hpm hK q hqP.1 hI hqd hneg c 1, trivial⟩
    | succ r ih => intro c; exact ⟨prQ_inv k e h1d hp hn hpm hK q hqP.1 hI hqd hneg c _, ih _⟩
  exact inv_list _ (hall r 1) n

theorem gOf_mult7 (r : Nat) : Mult intR (gOf 0 6 0 r) := gOf_mult 0 6 rfl amultJ7 r 0
theorem gOf_mult163 (r : Nat) : Mult intR (gOf 39 162 0 r) := gOf_mult 39 162 rfl amultJ163 r 0

end LibASymNG

#print axioms LibASymNG.powZ_comm
#print axioms LibASymNG.comp_mult
#print axioms LibASymNG.gOf_mult
#print axioms LibASymNG.gOf_split_pow
#print axioms LibASymNG.symO_global_split
#print axioms LibASymNG.gOf_inert_pow
#print axioms LibASymNG.symO_global_inert
#print axioms LibASymNG.gOf_mult7
#print axioms LibASymNG.gOf_mult163

#print axioms LibASymNG.powZ_mul
#print axioms LibASymNG.comp_pow
