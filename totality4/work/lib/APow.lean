/-
  lib/APow.lean — T46 shared library (G2457, for agent1 T48 (multiplicativity of the CM coefficients)):
  for a split prime p ≠ d with normalized π = (x, y) of norm p and p ∤ n:
    prodList, mem_prodList, sum_prodList, nd_prodList   products of two lists (own tools)
    cancel_pw     π^j a = π^j b ⇒ a = b
    inj_G         g γ = g′ γ′ with g, g′ ∈ G m and N γ = N γ′ = n ⇒ g = g′, γ = γ′
    char_mn       the normalized elements of norm p^m n are the products G m × nrmL(n)
    a_pmn         a(p^m n) = a(p^m) a(n)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ARec
import lib.AQPow

namespace LibAPow
open LibInt LibGcd LibNormPiA LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibNrmDec LibNormList
  LibNormSplit LibASum LibHeckeS LibFactorO LibEuclidO LibNormFactor LibInertPow LibInertA LibPiDvd
  LibApq LibASq LibAPn LibARec LibAQPow

def prodList (K : Int) : List (Int × Int) → List (Int × Int) → List (Int × Int)
  | [], _ => []
  | a :: A, B => mapM K a B ++ prodList K A B

theorem mem_prodList (K : Int) : ∀ (A B : List (Int × Int)) (g : Int × Int),
    g ∈ prodList K A B ↔ ∃ a b, a ∈ A ∧ b ∈ B ∧ g = mul K a b
  | [], B, g => ⟨(fun h => nomatch h), (fun hex => by obtain ⟨_, _, h, _⟩ := hex; exact nomatch h)⟩
  | a :: A, B, g => ⟨fun h => by
      cases mem_app_or _ _ h with
      | inl h' =>
        obtain ⟨b, hb, e⟩ := (mem_mapM K a B g).1 h'
        exact ⟨a, b, List.Mem.head A, hb, e⟩
      | inr h' =>
        obtain ⟨a', b, ha', hb, e⟩ := (mem_prodList K A B g).1 h'
        exact ⟨a', b, List.Mem.tail a ha', hb, e⟩,
    fun ⟨a', b, ha', hb, e⟩ => by
      cases mem_cons_split ha' with
      | inl e' => rw [e'] at e; exact mem_app_l _ ((mem_mapM K a B g).2 ⟨b, hb, e⟩)
      | inr h' => exact mem_app_r _ ((mem_prodList K A B g).2 ⟨a', b, h', hb, e⟩)⟩

theorem sum_prodList (K : Int) : ∀ A B : List (Int × Int), sumL (prodList K A B) = mul K (sumL A) (sumL B)
  | [], B => by
    show ((0, 0) : Int × Int) = mul K (0, 0) (sumL B)
    rw [mul_comm]; exact (mul_zero' K _).symm
  | a :: A, B => by
    show sumL (mapM K a B ++ prodList K A B) = mul K (add a (sumL A)) (sumL B)
    rw [sum_app, sum_mapM, sum_prodList K A B, add_mul']

theorem nd_mapM_on (K : Int) (a : Int × Int) : ∀ L : List (Int × Int), ND L →
    (∀ b b', b ∈ L → b' ∈ L → mul K a b = mul K a b' → b = b') → ND (mapM K a L)
  | [], _, _ => ND.nil
  | b :: L, ND.cons hb hL, hinj => ND.cons (fun h => by
      obtain ⟨b', hb', e⟩ := (mem_mapM K a L _).1 h
      have := hinj b b' (List.Mem.head L) (List.Mem.tail b hb') e
      rw [this] at hb; exact hb hb')
    (nd_mapM_on K a L hL (fun c c' hc hc' e => hinj c c' (List.Mem.tail b hc) (List.Mem.tail b hc') e))

theorem nd_prodList (K : Int) : ∀ (A B : List (Int × Int)), ND A → ND B →
    (∀ a a' b b', a ∈ A → a' ∈ A → b ∈ B → b' ∈ B → mul K a b = mul K a' b' → a = a' ∧ b = b') →
    ND (prodList K A B)
  | [], _, _, _, _ => ND.nil
  | a :: A, B, ND.cons ha hA, hB, hinj =>
    nd_app _ _
      (nd_mapM_on K a B hB (fun b b' hb hb' e => (hinj a a b b' (List.Mem.head A) (List.Mem.head A) hb hb' e).2))
      (nd_prodList K A B hA hB (fun a1 a2 b b' h1 h2 => hinj a1 a2 b b' (List.Mem.tail a h1) (List.Mem.tail a h2)))
      (fun g h1 h2 => by
        obtain ⟨b, hb, e1⟩ := (mem_mapM K a B g).1 h1
        obtain ⟨a', b', ha', hb', e2⟩ := (mem_prodList K A B g).1 h2
        have := (hinj a a' b b' (List.Mem.head A) (List.Mem.tail a ha') hb hb' (e1.symm.trans e2)).1
        rw [this] at ha; exact ha ha')

theorem cancel_pw {p : Nat} (hp1 : 1 < p) (K : Int) (π : Int × Int) (hπ : Nm K π = (p : Int)) :
    ∀ j (a b : Int × Int), mul K (pw K π j) a = mul K (pw K π j) b → a = b
  | 0, a, b, h => by
    have h' : mul K (1, 0) a = mul K (1, 0) b := h
    rw [one_mul', one_mul'] at h'; exact h'
  | j + 1, a, b, h => by
    have h' : mul K π (mul K (pw K π j) a) = mul K π (mul K (pw K π j) b) := by
      rw [mul_assoc, mul_assoc]; exact h
    exact cancel_pw hp1 K π hπ j a b (cancel_mul hp1 K π hπ _ _ h')

/-- π̄ dividing a product π^j γ with N γ = n, p ∤ n, is impossible. -/
theorem no_dv_mix (k : Nat) {p n : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp1 : 1 < p)
    (hd : ¬ IDv (p : Int) (4 * ((k + 2 : Nat) : Int) - 1)) (x y : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (hpn : ¬ p ∣ n) (j : Nat) (γ : Int × Int)
    (hγ : Nm ((k + 2 : Nat) : Int) γ = (n : Int))
    (h : Dv ((k + 2 : Nat) : Int) (cj (x, y)) (mul ((k + 2 : Nat) : Int) (pw ((k + 2 : Nat) : Int) (x, y) j) γ)) : False := by
  have hπc : Nm ((k + 2 : Nat) : Int) (cj (x, y)) = (p : Int) := (nm_cj _ _).trans hxy
  cases euclid_pi hP hp1 _ (cj (x, y)) hπc _ _ h with
  | inl h' => exact no_dv_pw k hP hp1 x y hxy hd j h'
  | inr h' =>
    obtain ⟨δ, hδ⟩ := h'
    obtain ⟨c, _, hnc⟩ := dv_norm k (cj (x, y)) δ γ hδ hπc hγ
    exact hpn ⟨c, hnc⟩

/-- **Injectivity of (g, γ) ↦ gγ on G m × (norm n).** -/
theorem inj_G (k : Nat) {p n : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp1 : 1 < p)
    (hd : ¬ IDv (p : Int) (4 * ((k + 2 : Nat) : Int) - 1)) (x y : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (hpn : ¬ p ∣ n) :
    ∀ m (g g' γ γ' : Int × Int), g ∈ G ((k + 2 : Nat) : Int) (x, y) m → g' ∈ G ((k + 2 : Nat) : Int) (x, y) m →
      Nm ((k + 2 : Nat) : Int) γ = (n : Int) → Nm ((k + 2 : Nat) : Int) γ' = (n : Int) →
      mul ((k + 2 : Nat) : Int) g γ = mul ((k + 2 : Nat) : Int) g' γ' → g = g' ∧ γ = γ'
  | 0, g, g', γ, γ', hg, hg', _, _, h => by
    rw [mem_single hg, mem_single hg'] at h ⊢
    rw [one_mul', one_mul'] at h
    exact ⟨rfl, h⟩
  | m + 1, g, g', γ, γ', hg, hg', hγ, hγ', h => by
    have hπN : Nm ((k + 2 : Nat) : Int) (x, y) = (p : Int) := hxy
    have hπc : Nm ((k + 2 : Nat) : Int) (cj (x, y)) = (p : Int) := (nm_cj _ _).trans hxy
    cases mem_app_or _ _ hg with
    | inl h1 =>
      obtain ⟨u, hu, e1⟩ := (mem_mapM _ _ _ g).1 h1
      cases mem_app_or _ _ hg' with
      | inl h2 =>
        obtain ⟨u', hu', e2⟩ := (mem_mapM _ _ _ g').1 h2
        rw [e1, e2, ← mul_assoc, ← mul_assoc] at h
        obtain ⟨eu, eγ⟩ := inj_G k hP hp1 hd x y hxy hpn m u u' γ γ' hu hu' hγ hγ' (cancel_mul hp1 _ _ hπc _ _ h)
        rw [e1, e2, eu]; exact ⟨rfl, eγ⟩
      | inr h2 =>
        exfalso
        rw [mem_single h2] at h
        rw [e1, ← mul_assoc] at h
        exact no_dv_mix k hP hp1 hd x y hxy hpn (m + 1) γ' hγ' ⟨_, h.symm⟩
    | inr h1 =>
      rw [mem_single h1] at h ⊢
      cases mem_app_or _ _ hg' with
      | inl h2 =>
        exfalso
        obtain ⟨u', _, e2⟩ := (mem_mapM _ _ _ g').1 h2
        rw [e2, ← mul_assoc] at h
        exact no_dv_mix k hP hp1 hd x y hxy hpn (m + 1) γ hγ ⟨_, h⟩
      | inr h2 =>
        rw [mem_single h2] at h ⊢
        exact ⟨rfl, cancel_pw hp1 _ _ hπN (m + 1) γ γ' h⟩

/-- the normalized elements of norm p^j n are the products of G j and those of norm n. -/
theorem pmn_char (k e : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) {p : Nat}
    (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp1 : 1 < p) (hpd : p ≠ e + 1) (x y : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (hπ : Nrm (e + 1) ((k + 2 : Nat) : Int) (x, y))
    (n : Nat) :
    ∀ j g, g ∈ nrmL k e (pN p j * n) ↔ g ∈ prodList ((k + 2 : Nat) : Int) (G ((k + 2 : Nat) : Int) (x, y) j) (nrmL k e n) := by
  have hD := prime_of_table h1 hp
  have hd : ¬ IDv (p : Int) (4 * ((k + 2 : Nat) : Int) - 1) := by rw [hK]; exact p_ndvd_d hD hp1 hpd
  have hπN : Nm ((k + 2 : Nat) : Int) (x, y) = (p : Int) := hxy
  have hπc : Nm ((k + 2 : Nat) : Int) (cj (x, y)) = (p : Int) := (nm_cj _ _).trans hxy
  intro j
  induction j with
  | zero =>
    intro g
    rw [show pN p 0 * n = n from Nat.one_mul n]
    refine ⟨fun h => (mem_prodList _ _ _ g).2 ⟨(1, 0), g, List.Mem.head _, h, (one_mul' _ g).symm⟩, fun h => ?_⟩
    obtain ⟨a, b, ha, hb, e1⟩ := (mem_prodList _ _ _ g).1 h
    rw [e1, mem_single ha, one_mul']; exact hb
  | succ j ih =>
    intro g
    refine ⟨fun hg => ?_, fun hg => ?_⟩
    · obtain ⟨hg1, hg2⟩ := (nrmL_iff k e _ g).1 hg
      have hg1' : Nm ((k + 2 : Nat) : Int) g = ((p * (pN p j * n) : Nat) : Int) := by
        rw [hg1, show pN p (j + 1) * n = p * (pN p j * n) by show p * pN p j * n = _; lib_nat]
      have side : ∀ π' : Int × Int, Nm ((k + 2 : Nat) : Int) π' = (p : Int) → Nrm (e + 1) ((k + 2 : Nat) : Int) π' →
          (∀ u, u ∈ G ((k + 2 : Nat) : Int) (x, y) j → mul ((k + 2 : Nat) : Int) π' u ∈ G ((k + 2 : Nat) : Int) (x, y) (j + 1)) →
          Dv ((k + 2 : Nat) : Int) π' g →
          g ∈ prodList ((k + 2 : Nat) : Int) (G ((k + 2 : Nat) : Int) (x, y) (j + 1)) (nrmL k e n) := fun π' h1' h2' hstep h3' => by
        obtain ⟨γ, hγ, hγN⟩ := cofactor k hp1 π' g h1' hg1' h3'
        have hγn : Nrm (e + 1) ((k + 2 : Nat) : Int) γ := nrm_cof e h1 hp hn hpm _ hK π' γ h2' (hγ ▸ hg2)
        obtain ⟨u, b, hu, hb, eub⟩ := (mem_prodList _ _ _ γ).1 ((ih γ).1 ((nrmL_iff k e _ γ).2 ⟨hγN, hγn⟩))
        refine (mem_prodList _ _ _ g).2 ⟨mul ((k + 2 : Nat) : Int) π' u, b, hstep u hu, hb, ?_⟩
        rw [hγ, eub, mul_assoc]
      cases divA hP hp1 _ (x, y) g ((pN p j * n : Nat) : Int) hπN hg1' with
      | inl h => exact side _ hπN hπ (fun u hu => mulπ_G _ _ j u hu) h
      | inr h =>
        have hstep : ∀ u, u ∈ G ((k + 2 : Nat) : Int) (x, y) j →
            mul ((k + 2 : Nat) : Int) (cj (x, y)) u ∈ G ((k + 2 : Nat) : Int) (x, y) (j + 1) :=
          fun u hu => mem_app_l _ ((mem_mapM _ _ _ _).2 ⟨u, hu, rfl⟩)
        exact side _ hπc (nrm_cj _ hK (x, y) hπ) hstep h
    · obtain ⟨u, b, hu, hb, e1⟩ := (mem_prodList _ _ _ g).1 hg
      obtain ⟨hu1, hu2⟩ := G_in k e h1 hp hK x y hxy hπ (j + 1) u hu
      obtain ⟨hb1, hb2⟩ := (nrmL_iff k e n b).1 hb
      refine (nrmL_iff k e _ g).2 ⟨?_, ?_⟩
      · rw [e1, norm_mul', hu1, hb1]; rfl
      · rw [e1]; exact nrm_mul hD _ hK _ _ hu2 hb2

theorem pmn_nd (k e : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) {p : Nat}
    (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp1 : 1 < p) (hpd : p ≠ e + 1) (x y : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (hπ : Nrm (e + 1) ((k + 2 : Nat) : Int) (x, y))
    (n : Nat) (hpn : ¬ p ∣ n) (m : Nat) :
    ND (prodList ((k + 2 : Nat) : Int) (G ((k + 2 : Nat) : Int) (x, y) m) (nrmL k e n)) := by
  have hD := prime_of_table h1 hp
  have hd : ¬ IDv (p : Int) (4 * ((k + 2 : Nat) : Int) - 1) := by rw [hK]; exact p_ndvd_d hD hp1 hpd
  have hπN : Nm ((k + 2 : Nat) : Int) (x, y) = (p : Int) := hxy
  have hπc : Nm ((k + 2 : Nat) : Int) (cj (x, y)) = (p : Int) := (nm_cj _ _).trans hxy
  exact
  nd_prodList _ _ _ (nd_G k hP hp1 x y hxy hd m) (nd_nrmL k e n) (fun a a' b b' ha ha' hb hb' h =>
    inj_G k hP hp1 hd x y hxy hpn m a a' b b' ha ha' ((nrmL_iff k e n b).1 hb).1 ((nrmL_iff k e n b').1 hb').1 h)

/-- **a(p^m n) = a(p^m) a(n) for p ∤ n.** -/
theorem a_pmn (k e : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) {p : Nat}
    (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp1 : 1 < p) (hpd : p ≠ e + 1) (x y : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (hπ : Nrm (e + 1) ((k + 2 : Nat) : Int) (x, y))
    (n : Nat) (hpn : ¬ p ∣ n) (m : Nat) :
    aS k e (pN p m * n) = mul ((k + 2 : Nat) : Int) (aS k e (pN p m)) (aS k e n) := by
  have hD := prime_of_table h1 hp
  have hd : ¬ IDv (p : Int) (4 * ((k + 2 : Nat) : Int) - 1) := by rw [hK]; exact p_ndvd_d hD hp1 hpd
  have hπN : Nm ((k + 2 : Nat) : Int) (x, y) = (p : Int) := hxy
  have hπc : Nm ((k + 2 : Nat) : Int) (cj (x, y)) = (p : Int) := (nm_cj _ _).trans hxy
  have char := pmn_char k e h1 hp hn hpm hK hP hp1 hpd x y hxy hπ n
  have nd := pmn_nd k e h1 hp hn hpm hK hP hp1 hpd x y hxy hπ n hpn m
  have hpow : aS k e (pN p m) = sumL (G ((k + 2 : Nat) : Int) (x, y) m) :=
    sum_eq _ (nd_nrmL k e _) _ (nd_G k hP hp1 x y hxy hd m) (G_char k e h1 hp hn hpm hK hP hp1 x y hxy hπ m)
  show sumL (nrmL k e (pN p m * n)) = _
  rw [sum_eq _ (nd_nrmL k e _) _ nd (char m), sum_prodList, hpow]
  rfl

end LibAPow

#print axioms LibAPow.mem_prodList
#print axioms LibAPow.sum_prodList
#print axioms LibAPow.nd_prodList
#print axioms LibAPow.cancel_pw
#print axioms LibAPow.inj_G
#print axioms LibAPow.pmn_char
#print axioms LibAPow.pmn_nd
#print axioms LibAPow.a_pmn

#print axioms LibAPow.nd_mapM_on
#print axioms LibAPow.no_dv_mix
