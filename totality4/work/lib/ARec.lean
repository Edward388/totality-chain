/-
  lib/ARec.lean — T46 shared library (G2454, for agent1 T48 (Hecke recursion at split primes)):
  for a split prime p ≠ d with normalized π = (x, y) of norm p:
    pN            p^m (own recursion)
    G             G 0 = [1], G (m + 1) = π̄·G m ++ [π^{m+1}]   (the list π^i π̄^{m−i}, i = 0 … m)
    G_in          members of G m are normalized of norm p^m
    mulπ_G        π·G m ⊆ G (m + 1)
    no_dv_pw      π̄ ∤ π^j
    nd_G          G m has no duplicates
    G_char        the normalized elements of norm p^m are exactly the members of G m
    a_pow         a(p^m) = Σ G m
    a_rec         a(p^{m+2}) = a(p) a(p^{m+1}) − p a(p^m)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.APn

namespace LibARec
open LibInt LibGcd LibNormPiA LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibNrmDec LibNormList
  LibNormSplit LibASum LibHeckeS LibFactorO LibEuclidO LibNormFactor LibInertPow LibInertA LibPiDvd
  LibApq LibASq LibAPn

def pN (p : Nat) : Nat → Nat
  | 0 => 1
  | m + 1 => p * pN p m

theorem pN_cast (p : Nat) : ∀ m, ((pN p m : Nat) : Int) = powI (p : Int) m
  | 0 => rfl
  | m + 1 => by
    show ((p * pN p m : Nat) : Int) = (p : Int) * powI (p : Int) m
    rw [← pN_cast p m]; rfl

def G (K : Int) (π : Int × Int) : Nat → List (Int × Int)
  | 0 => [(1, 0)]
  | m + 1 => mapM K (cj π) (G K π m) ++ [pw K π (m + 1)]

theorem mem_single {α : Type} {g a : α} (h : g ∈ [a]) : g = a := by
  cases mem_cons_split h with
  | inl e => exact e
  | inr h' => exact absurd h' (fun h => nomatch h)

theorem nrm_pw {d : Nat} (hd : 1 < d) (hD : ∀ x, x ∣ d → x = 1 ∨ x = d) (K : Int) (hK : 4 * K - 1 = (d : Int))
    (π : Int × Int) (hπ : Nrm d K π) : ∀ j, Nrm d K (pw K π j)
  | 0 => nrm_one hd K
  | j + 1 => nrm_mul hD K hK π (pw K π j) hπ (nrm_pw hd hD K hK π hπ j)

theorem norm_one (K : Int) : Nm K ((1, 0) : Int × Int) = 1 := by show N K 1 0 = 1; unfold N; lib_int

section
variable (k e : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
  (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
  {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp1 : 1 < p) (hpd : p ≠ e + 1) (x y : Int)
  (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (hπ : Nrm (e + 1) ((k + 2 : Nat) : Int) (x, y))

include h1 hp hK hxy hπ in
theorem G_in : ∀ m g, g ∈ G ((k + 2 : Nat) : Int) (x, y) m →
    Nm ((k + 2 : Nat) : Int) g = ((pN p m : Nat) : Int) ∧ Nrm (e + 1) ((k + 2 : Nat) : Int) g
  | 0, g, h => by rw [mem_single h]; exact ⟨norm_one _, nrm_one h1 _⟩
  | m + 1, g, h => by
    have hD := prime_of_table h1 hp
    cases mem_app_or _ _ h with
    | inl h' =>
      obtain ⟨γ, hγ, e1⟩ := (mem_mapM _ _ _ g).1 h'
      obtain ⟨hγ1, hγ2⟩ := G_in m γ hγ
      rw [e1]
      exact ⟨by rw [norm_mul', nm_cj, hγ1, show Nm ((k + 2 : Nat) : Int) (x, y) = (p : Int) from hxy]; rfl,
        nrm_mul hD _ hK _ _ (nrm_cj _ hK (x, y) hπ) hγ2⟩
    | inr h' =>
      rw [mem_single h']
      refine ⟨?_, nrm_pw h1 hD _ hK _ hπ (m + 1)⟩
      rw [norm_pw, pN_cast]
      show powI (N _ x y) (m + 1) = _
      rw [hxy]

theorem mulπ_G (K : Int) (π : Int × Int) : ∀ m g, g ∈ G K π m → mul K π g ∈ G K π (m + 1)
  | 0, g, h => by
    rw [mem_single h]
    exact mem_app_r _ (List.Mem.head _)
  | m + 1, g, h => by
    cases mem_app_or _ _ h with
    | inl h' =>
      obtain ⟨γ, hγ, e1⟩ := (mem_mapM _ _ _ g).1 h'
      have ih := mulπ_G K π m γ hγ
      refine mem_app_l _ ((mem_mapM _ _ _ _).2 ⟨mul K π γ, ih, ?_⟩)
      rw [e1, mul_assoc, mul_comm K π (cj π), ← mul_assoc]
    | inr h' =>
      rw [mem_single h']
      exact mem_app_r _ (List.Mem.head _)

include hP hp1 hxy in
theorem no_dv_pw (hd : ¬ IDv (p : Int) (4 * ((k + 2 : Nat) : Int) - 1)) :
    ∀ j, ¬ Dv ((k + 2 : Nat) : Int) (cj (x, y)) (pw ((k + 2 : Nat) : Int) (x, y) j)
  | 0, h => by
    obtain ⟨δ, hδ⟩ := h
    have hπc : Nm ((k + 2 : Nat) : Int) (cj (x, y)) = (p : Int) := (nm_cj _ _).trans hxy
    obtain ⟨c, _, h1c⟩ := dv_norm k (cj (x, y)) δ (1, 0) hδ hπc (norm_one _)
    have := le_of_dvd' (Nat.succ_pos 0) ⟨c, h1c⟩
    exact Nat.lt_irrefl 1 (Nat.lt_of_lt_of_le hp1 this)
  | j + 1, h => by
    have hπc : Nm ((k + 2 : Nat) : Int) (cj (x, y)) = (p : Int) := (nm_cj _ _).trans hxy
    cases euclid_pi hP hp1 _ (cj (x, y)) hπc _ _ h with
    | inl h' =>
      obtain ⟨δ, hδ⟩ := h'
      apply not_dv_cj k hP hp1 hd x y hxy
      refine ⟨cj δ, ?_⟩
      have := congrArg cj hδ
      rw [cj_mul, cj_cj] at this
      exact this
    | inr h' => exact no_dv_pw hd j h'

include hP hp1 hxy in
theorem nd_G (hd : ¬ IDv (p : Int) (4 * ((k + 2 : Nat) : Int) - 1)) : ∀ m, ND (G ((k + 2 : Nat) : Int) (x, y) m)
  | 0 => ND.cons (fun h => nomatch h) ND.nil
  | m + 1 => by
    have hπc : Nm ((k + 2 : Nat) : Int) (cj (x, y)) = (p : Int) := (nm_cj _ _).trans hxy
    refine nd_app _ _ (nd_mapM _ _ (fun a b h => cancel_mul hp1 _ _ hπc a b h) _ (nd_G hd m))
      (ND.cons (fun h => nomatch h) ND.nil) (fun g ha hb => ?_)
    obtain ⟨γ, _, e1⟩ := (mem_mapM _ _ _ g).1 ha
    rw [mem_single hb] at e1
    exact no_dv_pw k hP hp1 x y hxy hd (m + 1) ⟨γ, e1⟩

include h1 hp hn hpm hK hP hp1 hxy hπ in
/-- **The normalized elements of norm p^m are exactly the members of G m.** -/
theorem G_char : ∀ m g, g ∈ nrmL k e (pN p m) ↔ g ∈ G ((k + 2 : Nat) : Int) (x, y) m
  | 0, g => by
    refine (nrmL_iff k e 1 g).trans ⟨fun ⟨hg1, hg2⟩ => ?_, fun h => ?_⟩
    · cases unit_of_norm1 k g hg1 with
      | inl e1 => rw [e1]; exact List.Mem.head _
      | inr e1 =>
        exfalso
        rw [e1] at hg2
        obtain ⟨s, c, hc⟩ := hg2.2
        apply neg_one_of_table e hn
        refine ⟨s, c, ?_⟩
        have : rho ((k + 2 : Nat) : Int) ((-1, 0) : Int × Int) = -1 := by
          show -1 + 2 * ((k + 2 : Nat) : Int) * 0 = -1; lib_int
        rw [this] at hc
        rw [← hc]; lib_int
    · rw [mem_single h]; exact ⟨norm_one _, nrm_one h1 _⟩
  | m + 1, g => by
    refine ⟨fun hg => ?_, fun hg => (nrmL_iff k e _ g).2 (G_in k e h1 hp hK x y hxy hπ (m + 1) g hg)⟩
    obtain ⟨hg1, hg2⟩ := (nrmL_iff k e _ g).1 hg
    have hπN : Nm ((k + 2 : Nat) : Int) (x, y) = (p : Int) := hxy
    have hπc : Nm ((k + 2 : Nat) : Int) (cj (x, y)) = (p : Int) := (nm_cj _ _).trans hxy
    have hg1' : Nm ((k + 2 : Nat) : Int) g = ((p * pN p m : Nat) : Int) := hg1
    have side : ∀ π' : Int × Int, Nm ((k + 2 : Nat) : Int) π' = (p : Int) → Nrm (e + 1) ((k + 2 : Nat) : Int) π' →
        Dv ((k + 2 : Nat) : Int) π' g → ∃ γ, g = mul ((k + 2 : Nat) : Int) π' γ ∧ γ ∈ G ((k + 2 : Nat) : Int) (x, y) m :=
      fun π' h1' h2' h3' => by
        obtain ⟨γ, hγ, hγN⟩ := cofactor k hp1 π' g h1' hg1' h3'
        have hγn : Nrm (e + 1) ((k + 2 : Nat) : Int) γ := nrm_cof e h1 hp hn hpm _ hK π' γ h2' (hγ ▸ hg2)
        exact ⟨γ, hγ, (G_char m γ).1 ((nrmL_iff k e _ γ).2 ⟨hγN, hγn⟩)⟩
    cases divA hP hp1 _ (x, y) g ((pN p m : Nat) : Int) hπN hg1' with
    | inl h =>
      obtain ⟨γ, e1, hγ⟩ := side _ hπN hπ h
      rw [e1]; exact mulπ_G _ _ m γ hγ
    | inr h =>
      obtain ⟨γ, e1, hγ⟩ := side _ hπc (nrm_cj _ hK (x, y) hπ) h
      rw [e1]; exact mem_app_l _ ((mem_mapM _ _ _ _).2 ⟨γ, hγ, rfl⟩)

end

theorem sum_G (K : Int) (π : Int × Int) (m : Nat) :
    sumL (G K π (m + 1)) = add (mul K (cj π) (sumL (G K π m))) (pw K π (m + 1)) := by
  show sumL (mapM K (cj π) (G K π m) ++ [pw K π (m + 1)]) = _
  rw [sum_app, sum_mapM]
  obtain ⟨u, v⟩ := pw K π (m + 1)
  show add _ ((u + 0, v + 0) : Int × Int) = add _ (u, v)
  rw [pair_eq (by lib_int : u + 0 = u) (by lib_int : v + 0 = v)]

/-- the algebraic heart of the recursion. -/
theorem rec_alg (K : Int) : ∀ π s0 P : Int × Int,
    add (mul K (cj π) (add (mul K (cj π) s0) P)) (mul K π P) =
      add (mul K (add π (cj π)) (add (mul K (cj π) s0) P)) (mul K (neg (mul K π (cj π))) s0)
  | (x, y), (a, b), (u, v) => by
    dsimp only [mul, add, neg, cj]
    unfold mulA mulB
    exact pair_eq (by lib_int) (by lib_int)

/-- **Hecke recursion: a(p^{m+2}) = a(p) a(p^{m+1}) − p a(p^m).** -/
theorem a_rec (k e : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp1 : 1 < p) (hpd : p ≠ e + 1) (x y : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (hπ : Nrm (e + 1) ((k + 2 : Nat) : Int) (x, y)) (m : Nat) :
    aS k e (pN p (m + 2)) = add (mul ((k + 2 : Nat) : Int) (aS k e p) (aS k e (pN p (m + 1))))
      (mul ((k + 2 : Nat) : Int) (-(p : Int), 0) (aS k e (pN p m))) := by
  have hD := prime_of_table h1 hp
  have hd : ¬ IDv (p : Int) (4 * ((k + 2 : Nat) : Int) - 1) := by rw [hK]; exact p_ndvd_d hD hp1 hpd
  have hsum : ∀ j, aS k e (pN p j) = sumL (G ((k + 2 : Nat) : Int) (x, y) j) := fun j =>
    sum_eq _ (nd_nrmL k e _) _ (nd_G k hP hp1 x y hxy hd j) (G_char k e h1 hp hn hpm hK hP hp1 x y hxy hπ j)
  rw [hsum, hsum, hsum, a_split k e h1 hp hn hpm hK hP hp1 hpd x y hxy hπ, sum_G, sum_G, ← split_trace x y]
  have eP : pw ((k + 2 : Nat) : Int) (x, y) (m + 1 + 1) = mul ((k + 2 : Nat) : Int) (x, y) (pw ((k + 2 : Nat) : Int) (x, y) (m + 1)) := rfl
  have eN : ((-(p : Int), 0) : Int × Int) = neg (mul ((k + 2 : Nat) : Int) (x, y) (cj (x, y))) := by
    rw [mul_cj_self]; show _ = (-Nm _ (x, y), -0); rw [show Nm ((k + 2 : Nat) : Int) (x, y) = (p : Int) from hxy]; rfl
  rw [eP, eN]
  exact rec_alg _ (x, y) _ _

end LibARec

#print axioms LibARec.pN_cast
#print axioms LibARec.G_in
#print axioms LibARec.mulπ_G
#print axioms LibARec.no_dv_pw
#print axioms LibARec.nd_G
#print axioms LibARec.G_char
#print axioms LibARec.sum_G
#print axioms LibARec.rec_alg
#print axioms LibARec.a_rec

#print axioms LibARec.mem_single
#print axioms LibARec.nrm_pw
#print axioms LibARec.norm_one
