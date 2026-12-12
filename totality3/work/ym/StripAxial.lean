/-
  ym/StripAxial — T45, cycle 69 (Lad3 step 10, any compact group): the genuine 1 × A lattice strip, non-abelian.

  Links: bottom h_0…h_{A−1} (integrated), top t_k and vertical v_k (any fixed values; the remaining integrals are of
  constants). Plaquette k: U_k = h_k v_{k+1} t_k⁻¹ v_k⁻¹. Wilson loop around the strip: W = h_0⋯h_{A−1} · Y,
  Y = v_A t_{A−1}⁻¹ ⋯ t_0⁻¹ v_0⁻¹.
    tele            (v_k t_k v_{k+1}⁻¹)(v_{k+1} t_{k+1} v_{k+2}⁻¹)⋯ = v_k t_k⋯t_{k+n−1} v_{k+n}⁻¹
    strip_axial     It_A(h ↦ Π_k w(U_k) · tr ρ(W)) = d λ^A,   It_A(h ↦ Π_k w(U_k)) = z^A
  for a right-invariant linear μ with Schur averages μ(wρ_ik) = λδ_ik, μ(w) = z. Hence ⟨W⟩ = d (λ/z)^A for the lattice
  strip itself (no independence assumed): substitute h_k ↦ h_k X_k (X_k = v_k t_k v_{k+1}⁻¹, right invariance), the
  plaquettes become h_k, the loop becomes ρ((h_0X_0)⋯(h_{A−1}X_{A−1})) ρ(Y), and X_0⋯X_{A−1}Y = 1.

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.AxialAlg

namespace StripAxial

open YMChain LinkIntegral Strip2D Sandwich AxialAlg

variable {R : Type} (K : DetChain.CRing R) {G : Type} (Gp : Grp G) {ι : Type} [DecidableEq ι]
variable (t v : Nat → G)

def X (k : Nat) : G := Gp.mul (Gp.mul (v k) (t k)) (Gp.inv (v (k + 1)))

def xl (f : Nat → G) : Nat → Nat → List G
  | _, 0 => []
  | k, n + 1 => f k :: xl f (k + 1) n

def tp : Nat → Nat → G
  | _, 0 => Gp.one
  | k, n + 1 => Gp.mul (t k) (tp (k + 1) n)

def tinv : Nat → G
  | 0 => Gp.one
  | n + 1 => Gp.mul (Gp.inv (t n)) (tinv n)

def Y (A : Nat) : G := Gp.mul (Gp.mul (v A) (tinv Gp t A)) (Gp.inv (v 0))

def U (h : List G) : List G := zipMul Gp h (xl (fun k => Gp.inv (X Gp t v k)) 0 h.length)

theorem len_xl (f : Nat → G) : ∀ k n, (xl f k n).length = n
  | _, 0 => rfl
  | k, n + 1 => congrArg Nat.succ (len_xl f (k + 1) n)

/-- **Telescoping.** -/
theorem tele : ∀ (n k : Nat), gprod Gp (xl (X Gp t v) k n) = Gp.mul (Gp.mul (v k) (tp Gp t k n)) (Gp.inv (v (k + n)))
  | 0, k => by
    show Gp.one = Gp.mul (Gp.mul (v k) Gp.one) (Gp.inv (v (k + 0)))
    rw [Gp.mul_one, Nat.add_zero, Gp.mul_inv]
  | n + 1, k => by
    show Gp.mul (X Gp t v k) (gprod Gp (xl (X Gp t v) (k + 1) n)) = _
    rw [tele n (k + 1)]
    show Gp.mul (Gp.mul (Gp.mul (v k) (t k)) (Gp.inv (v (k + 1)))) (Gp.mul (Gp.mul (v (k + 1)) (tp Gp t (k + 1) n)) (Gp.inv (v (k + 1 + n))))
      = Gp.mul (Gp.mul (v k) (Gp.mul (t k) (tp Gp t (k + 1) n))) (Gp.inv (v (k + (n + 1))))
    rw [show k + 1 + n = k + (n + 1) from by rw [Nat.add_assoc, Nat.add_comm 1 n]]
    rw [Gp.assoc (Gp.mul (v k) (t k)), ← Gp.assoc (Gp.inv (v (k + 1))), ← Gp.assoc (Gp.inv (v (k + 1))), Gp.inv_mul,
      Gp.one_mul, ← Gp.assoc, ← Gp.assoc, Gp.assoc (v k)]

theorem tp_tinv : ∀ n, Gp.mul (tp Gp t 0 n) (tinv Gp t n) = Gp.one := by
  -- t_0⋯t_{n−1} · t_{n−1}⁻¹⋯t_0⁻¹ = 1; prove the shifted form
  have key : ∀ n k, Gp.mul (tp Gp t k (n + 1)) (Gp.inv (t (k + n))) = tp Gp t k n := by
    intro n
    induction n with
    | zero => intro k; show Gp.mul (Gp.mul (t k) Gp.one) (Gp.inv (t (k + 0))) = Gp.one; rw [Gp.mul_one, Nat.add_zero, Gp.mul_inv]
    | succ n ih =>
      intro k
      show Gp.mul (Gp.mul (t k) (tp Gp t (k + 1) (n + 1))) (Gp.inv (t (k + (n + 1)))) = Gp.mul (t k) (tp Gp t (k + 1) n)
      rw [Gp.assoc, show k + (n + 1) = k + 1 + n from by rw [Nat.add_assoc, Nat.add_comm n 1], ih (k + 1)]
  intro n
  induction n with
  | zero => show Gp.mul Gp.one Gp.one = Gp.one; rw [Gp.one_mul]
  | succ n ih =>
    show Gp.mul (tp Gp t 0 (n + 1)) (Gp.mul (Gp.inv (t n)) (tinv Gp t n)) = Gp.one
    have k0 := key n 0
    rw [Nat.zero_add] at k0
    rw [← Gp.assoc, k0]
    exact ih

theorem XY_one (A : Nat) : Gp.mul (gprod Gp (xl (X Gp t v) 0 A)) (Y Gp t v A) = Gp.one := by
  rw [tele Gp t v A 0, Nat.zero_add]
  show Gp.mul (Gp.mul (Gp.mul (v 0) (tp Gp t 0 A)) (Gp.inv (v A))) (Gp.mul (Gp.mul (v A) (tinv Gp t A)) (Gp.inv (v 0))) = Gp.one
  rw [Gp.assoc (Gp.mul (v 0) (tp Gp t 0 A)), ← Gp.assoc (Gp.inv (v A)), ← Gp.assoc (Gp.inv (v A)), Gp.inv_mul, Gp.one_mul,
    ← Gp.assoc, Gp.assoc (v 0), tp_tinv Gp t A, Gp.mul_one, Gp.mul_inv]

theorem zip_cancel : ∀ (h Xs : List G), h.length = Xs.length →
    zipMul Gp (zipMul Gp h Xs) (Xs.map Gp.inv) = h
  | [], [], _ => rfl
  | [], _ :: _, hl => absurd hl Nat.noConfusion
  | _ :: _, [], hl => absurd hl Nat.noConfusion
  | g :: h, x :: Xs, hl => by
    show Gp.mul (Gp.mul g x) (Gp.inv x) :: zipMul Gp (zipMul Gp h Xs) (Xs.map Gp.inv) = g :: h
    rw [Gp.assoc, Gp.mul_inv, Gp.mul_one, zip_cancel h Xs (Nat.succ.inj hl)]

theorem xl_map_inv (f : Nat → G) : ∀ k n, (xl f k n).map Gp.inv = xl (fun j => Gp.inv (f j)) k n
  | _, 0 => rfl
  | k, n + 1 => by show Gp.inv (f k) :: (xl f (k + 1) n).map Gp.inv = _ :: _; rw [xl_map_inv f (k + 1) n]

theorem len_zipMul : ∀ (h Xs : List G), h.length = Xs.length → (zipMul Gp h Xs).length = h.length
  | [], [], _ => rfl
  | [], _ :: _, hl => absurd hl Nat.noConfusion
  | _ :: _, [], hl => absurd hl Nat.noConfusion
  | _ :: h, _ :: Xs, hl => congrArg Nat.succ (len_zipMul h Xs (Nat.succ.inj hl))

theorem len_map_g {α β : Type} (f : α → β) : ∀ l : List α, (l.map f).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_map_g f l)

theorem It_ext_len (μ : (G → R) → R) (hμ : Lin K μ) : ∀ (A : Nat) (F F' : List G → R),
    (∀ c, c.length = A → F c = F' c) → It μ A F = It μ A F'
  | 0, F, F', h => h [] rfl
  | A + 1, F, F', h => hμ.ext _ _ (fun g => It_ext_len μ hμ A _ _ (fun c hc => h (g :: c) (congrArg Nat.succ hc)))

/-- **The 1 × A lattice strip, non-abelian, exactly.** -/
theorem strip_axial (μ : (G → R) → R) (hμ : Lin K μ) (hr : ∀ (f : G → R) (x : G), μ (fun g => f (Gp.mul g x)) = μ f)
    (ρ : G → ι → ι → R) (idx : List ι)
    (hom : ∀ g h i j, ρ (Gp.mul g h) i j = sumK K (fun k => K.mul (ρ g i k) (ρ h k j)) idx)
    (hone : ∀ i j, ρ Gp.one i j = delta K i j)
    (w : G → R) (lam z : R)
    (hschur : ∀ i k, μ (fun g => K.mul (w g) (ρ g i k)) = K.mul lam (delta K i k))
    (hsel1 : ∀ (i : ι) (x : ι → R), sumK K (fun k => K.mul (delta K i k) (x k)) idx = x i)
    (hz : μ w = z) (A : Nat) :
    It μ A (fun h => K.mul (wprod K w (U Gp t v h)) (sumK K (fun i => ρ (Gp.mul (gprod Gp h) (Y Gp t v A)) i i) idx))
        = K.mul (sumK K (fun _ => K.one) idx) (pwR K lam A) ∧
      It μ A (fun h => wprod K w (U Gp t v h)) = pwR K z A := by
  let Xs := xl (X Gp t v) 0 A
  have hXs : Xs.length = A := len_xl _ 0 A
  have hsub : ∀ F : List G → R, It μ A F = It μ A (fun c => F (zipMul Gp c Xs)) := fun F => by
    have := It_rinv K Gp μ hμ hr Xs F
    rw [hXs] at this
    exact this.symm
  have hU : ∀ c : List G, c.length = A → U Gp t v (zipMul Gp c Xs) = c := fun c hc => by
    show zipMul Gp (zipMul Gp c Xs) (xl (fun k => Gp.inv (X Gp t v k)) 0 (zipMul Gp c Xs).length) = c
    rw [len_zipMul Gp c Xs (hc.trans hXs.symm), hc, ← xl_map_inv Gp (X Gp t v) 0 A]
    exact zip_cancel Gp c Xs (hc.trans hXs.symm)
  constructor
  · rw [hsub]
    rw [It_ext_len K μ hμ A _ (fun c => sumK K (fun i => sumK K (fun j =>
        K.mul (K.mul (wprod K w c) (msand K ρ idx c (Xs.map ρ) i j)) (ρ (Y Gp t v A) j i)) idx) idx) (fun c hc => by
        rw [hU c hc, mul_sumK]
        refine sumK_ext K _ _ (fun i => ?_) idx
        rw [hom, mul_sumK]
        refine sumK_ext K _ _ (fun j => ?_) idx
        rw [rho_interleave K Gp ρ idx hom hone c Xs (hc.trans hXs.symm) i j, K.mul_assoc])]
    have step : ∀ i, It μ A (fun c => sumK K (fun j =>
        K.mul (K.mul (wprod K w c) (msand K ρ idx c (Xs.map ρ) i j)) (ρ (Y Gp t v A) j i)) idx)
        = sumK K (fun j => K.mul (ρ (Y Gp t v A) j i) (K.mul (pwR K lam A) (mlist K idx (Xs.map ρ) i j))) idx := by
      intro i
      rw [It_sum K μ hμ A _ idx]
      refine sumK_ext K _ _ (fun j => ?_) idx
      rw [It_ext K μ hμ A _ (fun c => K.mul (ρ (Y Gp t v A) j i) (K.mul (wprod K w c) (msand K ρ idx c (Xs.map ρ) i j)))
        (fun c => K.mul_comm _ _), It_smul K μ hμ]
      have sw := sandwich K μ hμ ρ idx w lam hschur hsel1 (Xs.map ρ) i j
      rw [len_map_g, hXs] at sw
      rw [sw]
    rw [It_sum K μ hμ A _ idx, sumK_ext K _ _ step]
    -- Σ_i Σ_j ρY_ji λ^A mlist_ij = λ^A Σ_i ρ(ΠX · Y)_ii = λ^A d
    have e : ∀ i, sumK K (fun j => K.mul (ρ (Y Gp t v A) j i) (K.mul (pwR K lam A) (mlist K idx (Xs.map ρ) i j))) idx
        = K.mul (pwR K lam A) (delta K i i) := fun i => by
      rw [← hone i i, ← XY_one Gp t v A, hom, mul_sumK]
      refine sumK_ext K _ _ (fun j => ?_) idx
      rw [rho_gprod K Gp ρ idx hom hone Xs i j, K.mul_comm (ρ (Y Gp t v A) j i), K.mul_assoc]
    rw [sumK_ext K _ _ e, ← mul_sumK, K.mul_comm]
    congr 1
    exact sumK_ext K _ _ (fun i => MaskSum.ip rfl) idx
  · rw [hsub]
    rw [It_ext_len K μ hμ A _ (wprod K w) (fun c hc => by rw [hU c hc])]
    clear hsub hU hXs
    induction A with
    | zero => rfl
    | succ A ih =>
      show μ (fun g => It μ A (fun c => K.mul (w g) (wprod K w c))) = K.mul (pwR K z A) z
      rw [hμ.ext _ (fun g => K.mul (w g) (It μ A (wprod K w))) (fun g => It_smul K μ hμ A (w g) _), ih]
      rw [hμ.ext _ (fun g => K.mul (pwR K z A) (w g)) (fun g => K.mul_comm _ _), hμ.smul, hz]

end StripAxial

#print axioms StripAxial.tele
#print axioms StripAxial.tp_tinv
#print axioms StripAxial.XY_one
#print axioms StripAxial.zip_cancel
#print axioms StripAxial.strip_axial
