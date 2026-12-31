/-
  lib/APn.lean — T46 shared library (G2452, for agent1 T48 (multiplicativity of the CM coefficients)):
  for a split prime p ≠ d with normalized π = (x, y) of norm p and any n with p ∤ n:
    mapM, mem_mapM, nd_mapM, sum_mapM, sum_app   own list tools
    both_dvd      π ∣ β and π̄ ∣ β with N β = pn ⇒ p ∣ n
    a_pn          a(pn) = a(p) a(n)        (nrmL(pn) = π·nrmL(n) ++ π̄·nrmL(n))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASq

namespace LibAPn
open LibInt LibGcd LibNormPiA LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibNrmDec LibNormList
  LibNormSplit LibASum LibHeckeS LibFactorO LibEuclidO LibNormFactor LibPrimeRepCount LibInertPow LibInertA LibPiDvd
  LibApq LibASq LibNormList

def mapM (K : Int) (π : Int × Int) : List (Int × Int) → List (Int × Int)
  | [] => []
  | γ :: L => mul K π γ :: mapM K π L

theorem mem_mapM (K : Int) (π : Int × Int) : ∀ (L : List (Int × Int)) (g : Int × Int),
    g ∈ mapM K π L ↔ ∃ γ, γ ∈ L ∧ g = mul K π γ
  | [], g => ⟨(fun h => nomatch h), (fun hex => by obtain ⟨_, h, _⟩ := hex; exact nomatch h)⟩
  | γ :: L, g => ⟨fun h => by
      cases mem_cons_split h with
      | inl e => exact ⟨γ, List.Mem.head L, e⟩
      | inr h' =>
        obtain ⟨δ, hδ, e⟩ := (mem_mapM K π L g).1 h'
        exact ⟨δ, List.Mem.tail γ hδ, e⟩,
    fun ⟨δ, hδ, e⟩ => by
      cases mem_cons_split hδ with
      | inl e' => rw [e, e']; exact List.Mem.head _
      | inr h' => exact List.Mem.tail _ ((mem_mapM K π L g).2 ⟨δ, h', e⟩)⟩

theorem nd_mapM (K : Int) (π : Int × Int) (hinj : ∀ a b, mul K π a = mul K π b → a = b) :
    ∀ L : List (Int × Int), ND L → ND (mapM K π L)
  | [], _ => ND.nil
  | γ :: L, ND.cons hγ hL => ND.cons (fun h => by
      obtain ⟨δ, hδ, e⟩ := (mem_mapM K π L _).1 h
      rw [hinj γ δ e] at hγ; exact hγ hδ) (nd_mapM K π hinj L hL)

theorem mul_add' (K : Int) : ∀ a b c : Int × Int, mul K a (add b c) = add (mul K a b) (mul K a c)
  | (a1, a2), (b1, b2), (c1, c2) => by
    show ((mulA K a1 a2 (b1 + c1) (b2 + c2), mulB K a1 a2 (b1 + c1) (b2 + c2)) : Int × Int) =
      (mulA K a1 a2 b1 b2 + mulA K a1 a2 c1 c2, mulB K a1 a2 b1 b2 + mulB K a1 a2 c1 c2)
    unfold mulA mulB; exact pair_eq (by lib_int) (by lib_int)

theorem add_mul' (K : Int) : ∀ a b c : Int × Int, mul K (add a b) c = add (mul K a c) (mul K b c)
  | (a1, a2), (b1, b2), (c1, c2) => by
    show ((mulA K (a1 + b1) (a2 + b2) c1 c2, mulB K (a1 + b1) (a2 + b2) c1 c2) : Int × Int) =
      (mulA K a1 a2 c1 c2 + mulA K b1 b2 c1 c2, mulB K a1 a2 c1 c2 + mulB K b1 b2 c1 c2)
    unfold mulA mulB; exact pair_eq (by lib_int) (by lib_int)

theorem sum_mapM (K : Int) (π : Int × Int) : ∀ L : List (Int × Int), sumL (mapM K π L) = mul K π (sumL L)
  | [] => by
    obtain ⟨x, y⟩ := π
    show ((0, 0) : Int × Int) = (mulA K x y 0 0, mulB K x y 0 0)
    unfold mulA mulB; exact pair_eq (by lib_int) (by lib_int)
  | γ :: L => by
    show add (mul K π γ) (sumL (mapM K π L)) = mul K π (add γ (sumL L))
    rw [sum_mapM K π L, mul_add']

theorem sum_app : ∀ A B : List (Int × Int), sumL (A ++ B) = add (sumL A) (sumL B)
  | [], B => by
    show sumL B = add (0, 0) (sumL B)
    obtain ⟨b1, b2⟩ := sumL B
    show ((b1, b2) : Int × Int) = (0 + b1, 0 + b2)
    exact pair_eq (by lib_int) (by lib_int)
  | a :: A, B => by
    show add a (sumL (A ++ B)) = add (add a (sumL A)) (sumL B)
    rw [sum_app A B]
    obtain ⟨a1, a2⟩ := a
    obtain ⟨s1, s2⟩ := sumL A
    obtain ⟨t1, t2⟩ := sumL B
    show ((a1 + (s1 + t1), a2 + (s2 + t2)) : Int × Int) = ((a1 + s1) + t1, (a2 + s2) + t2)
    exact pair_eq (by lib_int) (by lib_int)

/-- **π and π̄ both divide β only if p ∣ n.** -/
theorem both_dvd (k : Nat) {p n : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp1 : 1 < p)
    (hd : ¬ IDv (p : Int) (4 * ((k + 2 : Nat) : Int) - 1)) (x y : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (β : Int × Int)
    (hβ : Nm ((k + 2 : Nat) : Int) β = ((p * n : Nat) : Int))
    (h1 : Dv ((k + 2 : Nat) : Int) (x, y) β) (h2 : Dv ((k + 2 : Nat) : Int) (cj (x, y)) β) : p ∣ n := by
  have hπ : Nm ((k + 2 : Nat) : Int) (x, y) = (p : Int) := hxy
  have hπc : Nm ((k + 2 : Nat) : Int) (cj (x, y)) = (p : Int) := (nm_cj _ _).trans hxy
  obtain ⟨γ, hγ⟩ := h1
  obtain ⟨c, hc, hpc⟩ := dv_norm k (x, y) γ β hγ hπ hβ
  have hcn : c = n := (Nat.eq_of_mul_eq_mul_left (Nat.lt_trans (Nat.succ_pos 0) hp1) hpc).symm
  rw [hcn] at hc
  rw [hγ] at h2
  cases euclid_pi hP hp1 _ (cj (x, y)) hπc _ _ h2 with
  | inl h =>
    exfalso
    obtain ⟨δ, hδ⟩ := h
    apply not_dv_cj k hP hp1 hd x y hxy
    refine ⟨cj δ, ?_⟩
    have := congrArg cj hδ
    rw [cj_mul, cj_cj] at this
    exact this
  | inr h =>
    obtain ⟨δ, hδ⟩ := h
    obtain ⟨c', _, hnc⟩ := dv_norm k (cj (x, y)) δ γ hδ hπc hc
    exact ⟨c', hnc⟩

/-- **a(pn) = a(p) a(n) for p ∤ n.** -/
theorem a_pn (k e : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) {p : Nat}
    (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp1 : 1 < p) (hpd : p ≠ e + 1) (x y : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (hπ : Nrm (e + 1) ((k + 2 : Nat) : Int) (x, y))
    (n : Nat) (hpn : ¬ p ∣ n) :
    aS k e (p * n) = mul ((k + 2 : Nat) : Int) (aS k e p) (aS k e n) := by
  have hD := prime_of_table h1 hp
  have hdp : ¬ IDv (p : Int) (4 * ((k + 2 : Nat) : Int) - 1) := by rw [hK]; exact p_ndvd_d hD hp1 hpd
  have hπN : Nm ((k + 2 : Nat) : Int) (x, y) = (p : Int) := hxy
  have hπc : Nm ((k + 2 : Nat) : Int) (cj (x, y)) = (p : Int) := (nm_cj _ _).trans hxy
  have nπc := nrm_cj _ hK (x, y) hπ
  have mem : ∀ g, g ∈ nrmL k e (p * n) ↔
      g ∈ mapM ((k + 2 : Nat) : Int) (x, y) (nrmL k e n) ++ mapM ((k + 2 : Nat) : Int) (cj (x, y)) (nrmL k e n) := fun g => by
    refine (nrmL_iff k e (p * n) g).trans ⟨fun ⟨hg1, hg2⟩ => ?_, fun hg => ?_⟩
    · have side : ∀ π' : Int × Int, Nm ((k + 2 : Nat) : Int) π' = (p : Int) → Nrm (e + 1) ((k + 2 : Nat) : Int) π' →
          Dv ((k + 2 : Nat) : Int) π' g → g ∈ mapM ((k + 2 : Nat) : Int) π' (nrmL k e n) := fun π' h1' h2' h3' => by
        obtain ⟨γ, hγ, hγN⟩ := cofactor k hp1 π' g h1' hg1 h3'
        have hγn : Nrm (e + 1) ((k + 2 : Nat) : Int) γ := nrm_cof e h1 hp hn hpm _ hK π' γ h2' (hγ ▸ hg2)
        exact (mem_mapM _ _ _ g).2 ⟨γ, (nrmL_iff k e n γ).2 ⟨hγN, hγn⟩, hγ⟩
      cases divA hP hp1 _ (x, y) g (n : Int) hπN hg1 with
      | inl h => exact mem_app_l _ (side _ hπN hπ h)
      | inr h => exact mem_app_r _ (side _ hπc nπc h)
    · have back : ∀ π' : Int × Int, Nm ((k + 2 : Nat) : Int) π' = (p : Int) → Nrm (e + 1) ((k + 2 : Nat) : Int) π' →
          g ∈ mapM ((k + 2 : Nat) : Int) π' (nrmL k e n) →
          Nm ((k + 2 : Nat) : Int) g = ((p * n : Nat) : Int) ∧ Nrm (e + 1) ((k + 2 : Nat) : Int) g := fun π' h1' h2' hm => by
        obtain ⟨γ, hγ, e1⟩ := (mem_mapM _ _ _ g).1 hm
        obtain ⟨hγ1, hγ2⟩ := (nrmL_iff k e n γ).1 hγ
        rw [e1]
        exact ⟨by rw [norm_mul', h1', hγ1]; rfl, nrm_mul hD _ hK _ _ h2' hγ2⟩
      cases mem_app_or _ _ hg with
      | inl h => exact back _ hπN hπ h
      | inr h => exact back _ hπc nπc h
  have nd : ND (mapM ((k + 2 : Nat) : Int) (x, y) (nrmL k e n) ++ mapM ((k + 2 : Nat) : Int) (cj (x, y)) (nrmL k e n)) :=
    nd_app _ _ (nd_mapM _ _ (fun a b h => cancel_mul hp1 _ _ hπN a b h) _ (nd_nrmL k e n))
      (nd_mapM _ _ (fun a b h => cancel_mul hp1 _ _ hπc a b h) _ (nd_nrmL k e n))
      (fun g ha hb => by
        obtain ⟨γ, hγ, e1⟩ := (mem_mapM _ _ _ g).1 ha
        obtain ⟨δ, hδ, e2⟩ := (mem_mapM _ _ _ g).1 hb
        have hgN : Nm ((k + 2 : Nat) : Int) g = ((p * n : Nat) : Int) := by
          rw [e1, norm_mul', hπN, ((nrmL_iff k e n γ).1 hγ).1]; rfl
        exact hpn (both_dvd k hP hp1 hdp x y hxy g hgN ⟨γ, e1⟩ ⟨δ, e2⟩))
  have hs := sum_eq _ (nd_nrmL k e (p * n)) _ nd mem
  show sumL (nrmL k e (p * n)) = _
  rw [hs, sum_app, sum_mapM, sum_mapM, a_split k e h1 hp hn hpm hK hP hp1 hpd x y hxy hπ, ← split_trace x y,
    add_mul']
  rfl

end LibAPn

#print axioms LibAPn.mem_mapM
#print axioms LibAPn.nd_mapM
#print axioms LibAPn.sum_mapM
#print axioms LibAPn.sum_app
#print axioms LibAPn.both_dvd
#print axioms LibAPn.a_pn

#print axioms LibAPn.mul_add'
#print axioms LibAPn.add_mul'
