import lib.acc.AccCW1
/-
  lib/acc/AccCW2.lean — T46 shared library, P vs NP cell 5' (round 313, wall W50 attack (b'')). Second part of the
  Chevalley–Warning tool over F_3: products of square-monomial lists. mulL multiplies term lists (evL_mul), lengths
  add (lenLe_mul). For vectors v_i (row i: v i j, j < N), f_i = Σ_j v_ij x_j^2 is the list linL; polyL r is the
  term list of Π_{i<r} (1 + 2 f_i^2) (evL_poly), with all terms of length ≤ 2r (lenLe_poly). Hence for 2r < N,
  Σ_{x ∈ {0,1,2}^N} Π_{i<r} (1 + 2 f_i(x)^2) ≡ 0 (mod 3) (cw_sum).
    prodL_app, mulT, scaleL, appL, evL_app, evL_scale, mulL, evL_mul, lenLe, lenLe_app, len_app, lenLe_scale,
    lenLe_mul, lenLe_mono, lenLe_ok, linL, linV, evL_lin, lenLe_lin, fL, evL_f, lenLe_f, polyL, polyV, evL_poly,
    lenLe_poly, cw_sum
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccCW2
open LibMod
open LibAccCW1 (sumAll prodL evT evL lenOK terms_vanish sumAll_congr)

theorem prodL_app (x : Nat → Nat) : ∀ J K, prodL x (J ++ K) = prodL x J * prodL x K
  | [], K => (Nat.one_mul _).symm
  | j :: J, K => by
    show x j * x j * prodL x (J ++ K) = x j * x j * prodL x J * prodL x K
    rw [prodL_app x J K]
    generalize x j = a; generalize prodL x J = p; generalize prodL x K = q
    lib_nat

def mulT (t u : Prod Nat (List Nat)) : Prod Nat (List Nat) := (t.1 * u.1, t.2 ++ u.2)

def scaleL (t : Prod Nat (List Nat)) : List (Prod Nat (List Nat)) → List (Prod Nat (List Nat))
  | [] => []
  | u :: us => mulT t u :: scaleL t us

def appL : List (Prod Nat (List Nat)) → List (Prod Nat (List Nat)) → List (Prod Nat (List Nat))
  | [], us => us
  | t :: ts, us => t :: appL ts us

theorem evL_app (x : Nat → Nat) : ∀ ts us, evL (appL ts us) x = evL ts x + evL us x
  | [], us => (Nat.zero_add _).symm
  | t :: ts, us => by
    show evT t x + evL (appL ts us) x = evT t x + evL ts x + evL us x
    rw [evL_app x ts us, Nat.add_assoc]

theorem evL_scale (x : Nat → Nat) (t : Prod Nat (List Nat)) : ∀ us, evL (scaleL t us) x = evT t x * evL us x
  | [] => (Nat.mul_zero _).symm
  | u :: us => by
    show t.1 * u.1 * prodL x (t.2 ++ u.2) + evL (scaleL t us) x = t.1 * prodL x t.2 * (u.1 * prodL x u.2 + evL us x)
    rw [evL_scale x t us, prodL_app]
    show t.1 * u.1 * (prodL x t.2 * prodL x u.2) + t.1 * prodL x t.2 * evL us x
      = t.1 * prodL x t.2 * (u.1 * prodL x u.2 + evL us x)
    generalize t.1 = a; generalize u.1 = b; generalize prodL x t.2 = p; generalize prodL x u.2 = q
    generalize evL us x = e
    lib_nat

def mulL : List (Prod Nat (List Nat)) → List (Prod Nat (List Nat)) → List (Prod Nat (List Nat))
  | [], _ => []
  | t :: ts, us => appL (scaleL t us) (mulL ts us)

theorem evL_mul (x : Nat → Nat) : ∀ ts us, evL (mulL ts us) x = evL ts x * evL us x
  | [], _ => (Nat.zero_mul _).symm
  | t :: ts, us => by
    show evL (appL (scaleL t us) (mulL ts us)) x = (evT t x + evL ts x) * evL us x
    rw [evL_app, evL_scale, evL_mul x ts us]
    generalize evT t x = a; generalize evL ts x = b; generalize evL us x = c
    lib_nat

def lenLe (d : Nat) : List (Prod Nat (List Nat)) → Prop
  | [] => True
  | t :: ts => t.2.length ≤ d ∧ lenLe d ts

theorem lenLe_app (d : Nat) : ∀ ts us, lenLe d ts → lenLe d us → lenLe d (appL ts us)
  | [], _, _, h => h
  | _ :: ts, us, ⟨h1, h2⟩, h => ⟨h1, lenLe_app d ts us h2 h⟩

theorem len_app : ∀ (J K : List Nat), (J ++ K).length = J.length + K.length
  | [], K => (Nat.zero_add _).symm
  | _ :: J, K => by
    show (J ++ K).length + 1 = J.length + 1 + K.length
    rw [len_app J K]; lib_nat

theorem lenLe_scale (a b : Nat) (t : Prod Nat (List Nat)) (ht : t.2.length ≤ a) : ∀ us, lenLe b us → lenLe (a + b) (scaleL t us)
  | [], _ => trivial
  | u :: us, ⟨h1, h2⟩ => ⟨by show (t.2 ++ u.2).length ≤ a + b; rw [len_app]; exact Nat.add_le_add ht h1,
      lenLe_scale a b t ht us h2⟩

theorem lenLe_mul (a b : Nat) : ∀ ts us, lenLe a ts → lenLe b us → lenLe (a + b) (mulL ts us)
  | [], _, _, _ => trivial
  | t :: ts, us, ⟨h1, h2⟩, h => lenLe_app _ _ _ (lenLe_scale a b t h1 us h) (lenLe_mul a b ts us h2 h)

theorem lenLe_mono (a b : Nat) (hab : a ≤ b) : ∀ ts, lenLe a ts → lenLe b ts
  | [], _ => trivial
  | _ :: ts, ⟨h1, h2⟩ => ⟨Nat.le_trans h1 hab, lenLe_mono a b hab ts h2⟩

theorem lenLe_ok (d N : Nat) (h : d < N) : ∀ ts, lenLe d ts → lenOK N ts
  | [], _ => trivial
  | _ :: ts, ⟨h1, h2⟩ => ⟨Nat.lt_of_le_of_lt h1 h, lenLe_ok d N h ts h2⟩

/-- f = Σ_{j<N} c_j x_j^2 as a term list. -/
def linL (c : Nat → Nat) : Nat → List (Prod Nat (List Nat))
  | 0 => []
  | N + 1 => (c N, [N]) :: linL c N

def linV (c : Nat → Nat) (x : Nat → Nat) : Nat → Nat
  | 0 => 0
  | N + 1 => c N * (x N * x N) + linV c x N

theorem evL_lin (c : Nat → Nat) (x : Nat → Nat) : ∀ N, evL (linL c N) x = linV c x N
  | 0 => rfl
  | N + 1 => by
    show c N * (x N * x N * 1) + evL (linL c N) x = c N * (x N * x N) + linV c x N
    rw [evL_lin c x N, Nat.mul_one]

theorem lenLe_lin (c : Nat → Nat) : ∀ N, lenLe 1 (linL c N)
  | 0 => trivial
  | N + 1 => ⟨Nat.le_refl 1, lenLe_lin c N⟩

/-- 1 + 2 f^2 as a term list. -/
def fL (c : Nat → Nat) (N : Nat) : List (Prod Nat (List Nat)) :=
  (1, []) :: scaleL (2, []) (mulL (linL c N) (linL c N))

theorem evL_f (c : Nat → Nat) (x : Nat → Nat) (N : Nat) :
    evL (fL c N) x = 1 + 2 * (linV c x N * linV c x N) := by
  show 1 * 1 + evL (scaleL (2, []) (mulL (linL c N) (linL c N))) x = _
  rw [evL_scale, evL_mul, evL_lin]
  show 1 * 1 + 2 * 1 * (linV c x N * linV c x N) = _
  rw [Nat.mul_one, Nat.mul_one]

theorem lenLe_f (c : Nat → Nat) (N : Nat) : lenLe 2 (fL c N) :=
  ⟨Nat.zero_le 2, by
    have h := lenLe_scale 0 2 (2, []) (Nat.le_refl 0) _ (lenLe_mul 1 1 _ _ (lenLe_lin c N) (lenLe_lin c N))
    rw [Nat.zero_add] at h; exact h⟩

/-- Π_{i<r} (1 + 2 f_i^2), rows v i. -/
def polyL (v : Nat → Nat → Nat) (N : Nat) : Nat → List (Prod Nat (List Nat))
  | 0 => [(1, [])]
  | r + 1 => mulL (polyL v N r) (fL (v r) N)

def polyV (v : Nat → Nat → Nat) (N : Nat) (x : Nat → Nat) : Nat → Nat
  | 0 => 1
  | r + 1 => polyV v N x r * (1 + 2 * (linV (v r) x N * linV (v r) x N))

theorem evL_poly (v : Nat → Nat → Nat) (N : Nat) (x : Nat → Nat) : ∀ r, evL (polyL v N r) x = polyV v N x r
  | 0 => rfl
  | r + 1 => by
    show evL (mulL (polyL v N r) (fL (v r) N)) x = _
    rw [evL_mul, evL_poly v N x r, evL_f]; rfl

theorem lenLe_poly (v : Nat → Nat → Nat) (N : Nat) : ∀ r, lenLe (2 * r) (polyL v N r)
  | 0 => ⟨Nat.le_refl 0, trivial⟩
  | r + 1 => by
    have h := lenLe_mul (2 * r) 2 _ _ (lenLe_poly v N r) (lenLe_f (v r) N)
    rw [show 2 * r + 2 = 2 * (r + 1) by lib_nat] at h; exact h

/-- **Chevalley–Warning sum: for 2r < N, Σ_{x ∈ {0,1,2}^N} Π_{i<r} (1 + 2 f_i(x)^2) ≡ 0 (mod 3).** -/
theorem cw_sum (v : Nat → Nat → Nat) (N r : Nat) (h : 2 * r < N) :
    md 3 (sumAll N (fun x => polyV v N x r)) = 0 := by
  rw [sumAll_congr N (fun x => polyV v N x r) (evL (polyL v N r)) (fun x => (evL_poly v N x r).symm)]
  exact terms_vanish N _ (lenLe_ok _ N h _ (lenLe_poly v N r))

end LibAccCW2

#print axioms LibAccCW2.prodL_app
#print axioms LibAccCW2.evL_app
#print axioms LibAccCW2.evL_scale
#print axioms LibAccCW2.evL_mul
#print axioms LibAccCW2.lenLe_app
#print axioms LibAccCW2.len_app
#print axioms LibAccCW2.lenLe_scale
#print axioms LibAccCW2.lenLe_mul
#print axioms LibAccCW2.lenLe_mono
#print axioms LibAccCW2.lenLe_ok
#print axioms LibAccCW2.evL_lin
#print axioms LibAccCW2.lenLe_lin
#print axioms LibAccCW2.evL_f
#print axioms LibAccCW2.lenLe_f
#print axioms LibAccCW2.evL_poly
#print axioms LibAccCW2.lenLe_poly
#print axioms LibAccCW2.cw_sum
