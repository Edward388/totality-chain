/-
  lib/ASymNL.lean — T46 shared library (G2562, for agent1 (Sym^n of CM forms, all n: L(Sym^n f) = Π_i L(ψ^{n−2i}, s − i), local)):
    prodF, prodS, AllInv, inv_list    a list of Euler polynomials whose members invert their series:
                                      the product of the polynomials inverts the convolution of the series
    pr, pr_inv                        the component ψ^j |·|^i: poly2 (c W_j) (c² p^j) inverts c^m aJ_j(p^m)   (c = p^i)
    compsO, compsE                    the components of Sym^{2r+1} and Sym^{2r}
    symN_odd, symN_even               split p: L(Sym^n f) factors, for every n
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASym2L

namespace LibASymNL
open DetChain LibNewton LibCvAlg LibInt LibAVPoly LibAWeil LibHeckeS LibAJRec LibAHeckeJ LibARat
  LibGcd LibNormPiA LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum LibARec LibAPn LibFactorStrict
  LibASym3L LibASym2L

abbrev Pair := (Nat → Int) × (Nat → Int)

def prodF : List Pair → Nat → Int
  | [] => dl intR 1
  | x :: L => fun i => cv intR x.1 (prodF L) i

def prodS : List Pair → Nat → Int
  | [] => dl intR 1
  | x :: L => fun i => cv intR x.2 (prodS L) i

def AllInv : List Pair → Prop
  | [] => True
  | x :: L => (∀ k, cv intR x.1 x.2 k = dl intR 1 k) ∧ AllInv L

/-- **Product of inverses.** -/
theorem inv_list : ∀ L : List Pair, AllInv L → ∀ k, cv intR (prodF L) (prodS L) k = dl intR 1 k
  | [], _ => dl_dl
  | x :: L, ⟨hx, hL⟩ => inv_prod x.1 (prodF L) x.2 (prodS L) hx (inv_list L hL)

section split
variable (k e : Nat) (p : Nat) (T : Int)

def pr (c : Int) (j : Nat) : Pair :=
  (poly2 (c * lucas T (p : Int) j) (c * c * powI (p : Int) j), fun m => powZ c m * (aJ k e j (pN p m)).1)

def compsO : Int → Nat → List Pair
  | c, 0 => [pr k e p T c 1]
  | c, r + 1 => pr k e p T c (2 * (r + 1) + 1) :: compsO (c * (p : Int)) r

def compsE : Int → Nat → List Pair
  | c, 0 => [(poly2 c 0, fun m => powZ c m)]
  | c, r + 1 => pr k e p T c (2 * (r + 1)) :: compsE (c * (p : Int)) r

end split

theorem pr_inv (k e : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) {p : Nat}
    (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp1 : 1 < p) (hpd : p ≠ e + 1) (x y : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (hπ : Nrm (e + 1) ((k + 2 : Nat) : Int) (x, y)) (c : Int) (j : Nat) :
    ∀ n, cv intR (pr k e p (2 * x + y) c j).1 (pr k e p (2 * x + y) c j).2 n = dl intR 1 n := fun n => by
  show cv intR (poly2 (c * lucas (2 * x + y) (p : Int) j) (c * c * powI (p : Int) j))
    (fun m => powZ c m * (aJ k e j (pN p m)).1) n = _
  rw [cv_ext intR n _ _ (fun m => powZ c m * (aJ k e j (pN p m)).1)
    (V (c * lucas (2 * x + y) (p : Int) j) (c * c * powI (p : Int) j)) (fun _ => rfl) (fun m => by
      show powZ c m * (aJ k e j (pN p m)).1 = _
      rw [aJ_pow k e j h1 hp hn hpm hK hP hp1 hpd x y hxy hπ m]
      exact (v_scale c _ _ m).1)]
  exact inv_V _ _ n

/-- **Sym^{2r+1} of a CM form at a split prime.** -/
theorem symN_odd (k e : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) {p : Nat}
    (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp1 : 1 < p) (hpd : p ≠ e + 1) (x y : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (hπ : Nrm (e + 1) ((k + 2 : Nat) : Int) (x, y)) :
    ∀ r c n, cv intR (prodF (compsO k e p (2 * x + y) c r)) (prodS (compsO k e p (2 * x + y) c r)) n = dl intR 1 n := by
  intro r
  have hall : ∀ r c, AllInv (compsO k e p (2 * x + y) c r) := by
    intro r
    induction r with
    | zero => intro c; exact ⟨pr_inv k e h1 hp hn hpm hK hP hp1 hpd x y hxy hπ c 1, trivial⟩
    | succ r ih => intro c; exact ⟨pr_inv k e h1 hp hn hpm hK hP hp1 hpd x y hxy hπ c _, ih _⟩
  intro c
  exact inv_list _ (hall r c)

/-- **Sym^{2r} of a CM form at a split prime.** -/
theorem symN_even (k e : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) {p : Nat}
    (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp1 : 1 < p) (hpd : p ≠ e + 1) (x y : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (hπ : Nrm (e + 1) ((k + 2 : Nat) : Int) (x, y)) :
    ∀ r c n, cv intR (prodF (compsE k e p (2 * x + y) c r)) (prodS (compsE k e p (2 * x + y) c r)) n = dl intR 1 n := by
  intro r
  have hall : ∀ r c, AllInv (compsE k e p (2 * x + y) c r) := by
    intro r
    induction r with
    | zero =>
      intro c
      refine ⟨fun n => ?_, trivial⟩
      show cv intR (poly2 c 0) (fun m => powZ c m) n = _
      rw [cv_ext intR n _ _ (fun m => powZ c m) (V c 0) (fun _ => rfl) (fun m => (geo_V c m).1)]
      exact inv_V _ _ n
    | succ r ih => intro c; exact ⟨pr_inv k e h1 hp hn hpm hK hP hp1 hpd x y hxy hπ c _, ih _⟩
  intro c
  exact inv_list _ (hall r c)

end LibASymNL

#print axioms LibASymNL.inv_list
#print axioms LibASymNL.pr_inv
#print axioms LibASymNL.symN_odd
#print axioms LibASymNL.symN_even
