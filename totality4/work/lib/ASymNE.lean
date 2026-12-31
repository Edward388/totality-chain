/-
  lib/ASymNE.lean — T46 shared library (G2575b, G2578, for agent1 (L(Sym^{2r} f) = Π_{i<r} L(ψ^{2r−2i}, s − i) · L(χ_d^r, s − r))):
    lastF, lastF_mult        n ↦ (χ_d(n) n)^i is multiplicative
    gEf, gEf_mult            ⋆_{i<r} n^i aJ_{2r−2i}(n) ⋆ (χ_d(n) n)^r, multiplicative (+ d = 7, 163)
    gEf_split_pow            split p: prime power values = the local series of lib/ASymNL.compsE
    compsEQp, gEf_inert_pow  inert q: scale q^i on the ψ-components, (−q)^r on the last one
    symE_global_split, symE_global_inert   every split / inert Euler factor is the Sym^{2r} Euler factor
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AChi

namespace LibASymNE
open DetChain LibNewton LibCvAlg LibInt LibAVPoly LibAWeil LibHeckeS LibAJRec LibAHeckeJ LibARat
  LibGcd LibNormPiA LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum LibARec LibAPn LibFactorStrict
  LibASym3L LibASym2L LibASymNL LibASymNQ LibASym3G LibASymNG LibAChi LibInertA LibDirConv LibDirConvPow LibAJMult2 LibAMult

def lastF (k e i : Nat) (n : Nat) : Int := powZ (chiD k e n * (n : Int)) i

theorem lastF_mult (k e i : Nat) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (hM : MultJStmt k e 0) :
    Mult intR (lastF k e i) := fun a b ha hb hc => by
  have h := chiD_mult k e hK hM a b ha hb hc
  show powZ (chiD k e (a * b) * ((a * b : Nat) : Int)) i = powZ (chiD k e a * (a : Int)) i * powZ (chiD k e b * (b : Int)) i
  have h' : chiD k e (a * b) = chiD k e a * chiD k e b := h
  rw [h', ← powZ_mul, show ((a * b : Nat) : Int) = (a : Int) * (b : Int) from rfl]
  generalize chiD k e a = A
  generalize chiD k e b = B
  generalize (a : Int) = X
  generalize (b : Int) = Y
  rw [show A * B * (X * Y) = A * X * (B * Y) by lib_int]

def gEf (k e : Nat) : Nat → Nat → Nat → Int
  | i, 0 => lastF k e i
  | i, r + 1 => dconv intR (comp k e i (2 * (r + 1))) (gEf k e (i + 1) r)

theorem gEf_mult (k e : Nat) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (hM : ∀ j, MultJStmt k e j) :
    ∀ r i, Mult intR (gEf k e i r)
  | 0, i => lastF_mult k e i hK (hM 0)
  | r + 1, i => fun a b ha hb hc =>
    dconv_mult intR _ _ (comp_mult k e i _ hK (hM _)) (gEf_mult k e hK hM r (i + 1)) a b ha hb hc

theorem gEf_mult7 (r : Nat) : Mult intR (gEf 0 6 0 r) := gEf_mult 0 6 rfl amultJ7 r 0
theorem gEf_mult163 (r : Nat) : Mult intR (gEf 39 162 0 r) := gEf_mult 39 162 rfl amultJ163 r 0

theorem gEf_split_pow (k e : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) {p : Nat}
    (hpP : LibPrimePow.Prime p) (hpd : p ≠ e + 1) (x y : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (hπ : Nrm (e + 1) ((k + 2 : Nat) : Int) (x, y)) (T : Int) :
    ∀ r i (c : Int), c = powZ (p : Int) i → ∀ m, gEf k e i r (p ^ m) = prodS (compsE k e p T c r) m
  | 0, i, c, hc, m => by
    show powZ (chiD k e (p ^ m) * ((p ^ m : Nat) : Int)) i = cv intR (fun m => powZ c m) (dl intR 1) m
    rw [cv_dl_r, chiD_split k e h1 hp hn hpm hK hpP hpd x y hxy hπ m, ← powZ_nat,
      show (1 : Int) * powZ (p : Int) m = powZ (p : Int) m by generalize powZ (p : Int) m = P; lib_int, powZ_comm, ← hc]
    generalize powZ c m = A
    show A = A * 1; lib_int
  | r + 1, i, c, hc, m => by
    show dconv intR _ _ (p ^ m) = cv intR (fun m => powZ c m * (aJ k e (2 * (r + 1)) (pN p m)).1)
      (prodS (compsE k e p T (c * (p : Int)) r)) m
    rw [dconv_pow intR hpP]
    exact cv_ext intR m _ _ _ _ (fun t => comp_pow k e i _ p c hc t)
      (fun t => gEf_split_pow k e h1 hp hn hpm hK hpP hpd x y hxy hπ T r (i + 1) (c * (p : Int))
        (by rw [hc]; show _ = (p : Int) * powZ (p : Int) i; generalize powZ (p : Int) i = P; lib_int) t)

/-- **Global Sym^{2r} at a split prime.** -/
theorem symE_global_split (k e : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) {p : Nat}
    (hpP : LibPrimePow.Prime p) (hpd : p ≠ e + 1) (x y : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (hπ : Nrm (e + 1) ((k + 2 : Nat) : Int) (x, y)) (r n : Nat) :
    cv intR (prodF (compsE k e p (2 * x + y) 1 r)) (fun m => gEf k e 0 r (p ^ m)) n = dl intR 1 n := by
  rw [cv_ext intR n _ _ _ (prodS (compsE k e p (2 * x + y) 1 r)) (fun _ => rfl)
    (fun m => gEf_split_pow k e h1 hp hn hpm hK hpP hpd x y hxy hπ (2 * x + y) r 0 1 rfl m)]
  exact symN_even k e h1 hp hn hpm hK hpP.2 hpP.1 hpd x y hxy hπ r 1 n

section inert
variable (k e : Nat) (q : Nat)

def compsEQp : Int → Int → Nat → List Pair
  | _, s, 0 => [(poly2 s 0, fun m => powZ s m)]
  | c, s, r + 1 => prQ k e q c (2 * (r + 1)) :: compsEQp (c * (q : Int)) (s * -(q : Int)) r

end inert

theorem gEf_inert_pow (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    {q : Nat} (hqP : LibPrimePow.Prime q) (hI : Inert ((k + 2 : Nat) : Int) q) (hqd : ¬ IDv ((e + 1 : Nat) : Int) (q : Int))
    (hneg : aZ k e (q * q) = -(q : Int)) :
    ∀ r i (c s : Int), c = powZ (q : Int) i → s = powZ (-(q : Int)) i → ∀ m,
      gEf k e i r (q ^ m) = prodS (compsEQp k e q c s r) m
  | 0, i, c, s, _, hs, m => by
    show powZ (chiD k e (q ^ m) * ((q ^ m : Nat) : Int)) i = cv intR (fun m => powZ s m) (dl intR 1) m
    rw [cv_dl_r, chiD_inert k e h1d hp hn hpm hK hqP hI hqd hneg m, ← powZ_nat, ← powZ_mul,
      show (-1 : Int) * (q : Int) = -(q : Int) by lib_int, powZ_comm, ← hs]
    generalize powZ s m = A
    show A = A * 1; lib_int
  | r + 1, i, c, s, hc, hs, m => by
    show dconv intR _ _ (q ^ m) = cv intR (fun m => powZ c m * (aJ k e (2 * (r + 1)) (pN q m)).1)
      (prodS (compsEQp k e q (c * (q : Int)) (s * -(q : Int)) r)) m
    rw [dconv_pow intR hqP]
    exact cv_ext intR m _ _ _ _ (fun t => comp_pow k e i _ q c hc t)
      (fun t => gEf_inert_pow k e h1d hp hn hpm hK hqP hI hqd hneg r (i + 1) (c * (q : Int)) (s * -(q : Int))
        (by rw [hc]; show _ = (q : Int) * powZ (q : Int) i; generalize powZ (q : Int) i = P; lib_int)
        (by rw [hs]; show _ = -(q : Int) * powZ (-(q : Int)) i; generalize powZ (-(q : Int)) i = P; lib_int) t)

/-- **Global Sym^{2r} at an inert prime.** -/
theorem symE_global_inert (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    {q : Nat} (hqP : LibPrimePow.Prime q) (hI : Inert ((k + 2 : Nat) : Int) q) (hqd : ¬ IDv ((e + 1 : Nat) : Int) (q : Int))
    (hneg : aZ k e (q * q) = -(q : Int)) (r n : Nat) :
    cv intR (prodF (compsEQp k e q 1 1 r)) (fun m => gEf k e 0 r (q ^ m)) n = dl intR 1 n := by
  rw [cv_ext intR n _ _ _ (prodS (compsEQp k e q 1 1 r)) (fun _ => rfl)
    (fun m => gEf_inert_pow k e h1d hp hn hpm hK hqP hI hqd hneg r 0 1 1 rfl rfl m)]
  have hall : ∀ r c s, AllInv (compsEQp k e q c s r) := by
    intro r
    induction r with
    | zero =>
      intro c s
      refine ⟨fun n => ?_, trivial⟩
      show cv intR (poly2 s 0) (fun m => powZ s m) n = _
      rw [cv_ext intR n _ _ (fun m => powZ s m) (V s 0) (fun _ => rfl) (fun m => (geo_V s m).1)]
      exact inv_V _ _ n
    | succ r ih => intro c s; exact ⟨prQ_inv k e h1d hp hn hpm hK q hqP.1 hI hqd hneg c _, ih _ _⟩
  exact inv_list _ (hall r 1 1) n

end LibASymNE

#print axioms LibASymNE.lastF_mult
#print axioms LibASymNE.gEf_mult
#print axioms LibASymNE.gEf_mult7
#print axioms LibASymNE.gEf_split_pow
#print axioms LibASymNE.symE_global_split
#print axioms LibASymNE.gEf_inert_pow
#print axioms LibASymNE.symE_global_inert

#print axioms LibASymNE.gEf_mult163
