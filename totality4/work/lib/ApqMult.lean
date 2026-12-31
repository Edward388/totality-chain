/-
  lib/ApqMult.lean — T46 shared library (G2444, for agent1 T48 (multiplicativity of the CM coefficients)):
  for distinct split primes p, q ≠ d with normalized π = (x, y), ρ = (u, v) of norms p, q:
    mul_cj_self   β β̄ = (N β, 0)
    divA          N β = pq ⇒ π ∣ β or π̄ ∣ β
    cofactor      π ∣ β, N β = pq ⇒ β = π γ with N γ = q
    nrm_cof       π, πγ normalized ⇒ γ normalized
    mem_four      the normalized elements of norm pq are exactly πρ, πρ̄, π̄ρ, π̄ρ̄
    hard_ne       πρ′ ≠ π̄ρ̄′
    sum_eq        duplicate-free lists with the same members have the same sum
    a_mult        a(pq) = a(p) a(q)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.InertA
import lib.NormFactor

namespace LibApq
open LibInt LibGcd LibNormPiA LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibNrmDec LibNormList
  LibNormSplit LibASum LibHeckeS LibFactorO LibEuclidO LibNormFactor LibPrimeRepCount LibInertPow LibInertA LibPiDvd

theorem mul_cj_self (K : Int) : ∀ a : Int × Int, mul K a (cj a) = (Nm K a, 0)
  | (a1, a2) => by
    show ((mulA K a1 a2 (a1 + a2) (-a2), mulB K a1 a2 (a1 + a2) (-a2)) : Int × Int) = (N K a1 a2, 0)
    unfold mulA mulB N; exact pair_eq (by lib_int) (by lib_int)

theorem nm_cj (K : Int) : ∀ a : Int × Int, Nm K (cj a) = Nm K a
  | (x, y) => by show N K (x + y) (-y) = N K x y; unfold N; lib_int

/-- **π or π̄ divides β.** -/
theorem divA {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp1 : 1 < p) (K : Int) (π β : Int × Int) (q : Int)
    (hπ : Nm K π = (p : Int)) (hβ : Nm K β = (p : Int) * q) : Dv K π β ∨ Dv K (cj π) β := by
  have h : Dv K π (mul K β (cj β)) := ⟨mul K (cj π) (q, 0), by
    rw [mul_cj_self, hβ, mul_assoc, mul_cj_self, hπ]
    show (((p : Int) * q, 0) : Int × Int) = (mulA K (p : Int) 0 q 0, mulB K (p : Int) 0 q 0)
    unfold mulA mulB; exact pair_eq (by lib_int) (by lib_int)⟩
  cases euclid_pi hP hp1 K π hπ β (cj β) h with
  | inl h1 => exact Or.inl h1
  | inr h2 =>
    obtain ⟨γ, hγ⟩ := h2
    refine Or.inr ⟨cj γ, ?_⟩
    have := congrArg cj hγ
    rw [cj_cj, cj_mul] at this
    exact this

theorem dv_norm (k : Nat) {p n : Nat} (π γ β : Int × Int) (h : β = mul ((k + 2 : Nat) : Int) π γ)
    (hπ : Nm ((k + 2 : Nat) : Int) π = (p : Int)) (hβ : Nm ((k + 2 : Nat) : Int) β = (n : Int)) :
    ∃ c : Nat, Nm ((k + 2 : Nat) : Int) γ = (c : Int) ∧ n = p * c := by
  obtain ⟨c, hc⟩ := nonneg_N k γ.1 γ.2
  have hc' : Nm ((k + 2 : Nat) : Int) γ = (c : Int) := hc
  refine ⟨c, hc', ?_⟩
  have e := norm_mul' ((k + 2 : Nat) : Int) π γ
  rw [← h, hβ, hπ, hc'] at e
  exact Int.ofNat.inj e

/-- **The cofactor has norm q.** -/
theorem cofactor (k : Nat) {p q : Nat} (hp1 : 1 < p) (π β : Int × Int) (hπ : Nm ((k + 2 : Nat) : Int) π = (p : Int))
    (hβ : Nm ((k + 2 : Nat) : Int) β = ((p * q : Nat) : Int)) (h : Dv ((k + 2 : Nat) : Int) π β) :
    ∃ γ : Int × Int, β = mul ((k + 2 : Nat) : Int) π γ ∧ Nm ((k + 2 : Nat) : Int) γ = (q : Int) := by
  obtain ⟨γ, hγ⟩ := h
  obtain ⟨c, hc, hpc⟩ := dv_norm k π γ β hγ hπ hβ
  refine ⟨γ, hγ, ?_⟩
  rw [hc, Nat.eq_of_mul_eq_mul_left (Nat.lt_trans (Nat.succ_pos 0) hp1) hpc]

/-- **A cofactor of a normalized element by a normalized one is normalized.** -/
theorem nrm_cof (e : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (K : Int) (hK : 4 * K - 1 = ((e + 1 : Nat) : Int)) (π γ : Int × Int)
    (hπ : Nrm (e + 1) K π) (hβ : Nrm (e + 1) K (mul K π γ)) : Nrm (e + 1) K γ := by
  have hr := res_right K (e + 1) hK π γ hβ.1
  cases (nrm_one_of e h1 hp hn hpm K γ hr).1 with
  | inl h => exact h
  | inr h =>
    exfalso
    have h2 := nrm_mul (prime_of_table h1 hp) K hK π (neg γ) hπ h
    rw [mul_neg] at h2
    exact nrm_sign e h1 hp hn hpm K _ hβ h2

theorem mem_cons3 {α : Type} {g a b c d : α} (h : g ∈ [a, b, c, d]) : g = a ∨ g = b ∨ g = c ∨ g = d := by
  cases mem_cons_split h with
  | inl e => exact Or.inl e
  | inr h =>
    cases mem_cons_split h with
    | inl e => exact Or.inr (Or.inl e)
    | inr h =>
      cases mem_cons_split h with
      | inl e => exact Or.inr (Or.inr (Or.inl e))
      | inr h =>
        cases mem_cons_split h with
        | inl e => exact Or.inr (Or.inr (Or.inr e))
        | inr h => exact absurd h (fun h => nomatch h)

theorem mem_of4 {α : Type} {g a b c d : α} (h : g = a ∨ g = b ∨ g = c ∨ g = d) : g ∈ [a, b, c, d] := by
  rcases h with e | e | e | e <;> rw [e]
  · exact List.Mem.head _
  · exact List.Mem.tail _ (List.Mem.head _)
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))

theorem remove (a : Int × Int) : ∀ M : List (Int × Int), ND M → a ∈ M →
    ∃ M' : List (Int × Int), ND M' ∧ sumL M = add a (sumL M') ∧ (∀ g, g ∈ M' ↔ (g ∈ M ∧ g ≠ a))
  | [], _, h => nomatch h
  | b :: M0, ND.cons hb hM0, h => by
    cases mem_cons_split h with
    | inl e =>
      refine ⟨M0, hM0, by rw [e]; rfl, fun g => ⟨fun hg => ⟨List.Mem.tail b hg, fun eg => ?_⟩, fun ⟨hg, ne⟩ => ?_⟩⟩
      · rw [eg, e] at hg; exact hb hg
      · cases mem_cons_split hg with
        | inl eb => exact absurd (eb.trans e.symm) ne
        | inr h' => exact h'
    | inr h' =>
      obtain ⟨M0', hND, hsum, hmem⟩ := remove a M0 hM0 h'
      refine ⟨b :: M0', ND.cons (fun hb' => hb ((hmem b).1 hb').1) hND, ?_, fun g => ⟨fun hg => ?_, fun ⟨hg, ne⟩ => ?_⟩⟩
      · show add b (sumL M0) = add a (add b (sumL M0'))
        rw [hsum]
        obtain ⟨a1, a2⟩ := a
        obtain ⟨b1, b2⟩ := b
        obtain ⟨s1, s2⟩ := sumL M0'
        show ((b1 + (a1 + s1), b2 + (a2 + s2)) : Int × Int) = (a1 + (b1 + s1), a2 + (b2 + s2))
        exact pair_eq (by lib_int) (by lib_int)
      · cases mem_cons_split hg with
        | inl eg => exact ⟨by rw [eg]; exact List.Mem.head M0, fun ega => hb (by rw [← eg, ega]; exact h')⟩
        | inr hg' => exact ⟨List.Mem.tail b ((hmem g).1 hg').1, ((hmem g).1 hg').2⟩
      · cases mem_cons_split hg with
        | inl eg => rw [eg]; exact List.Mem.head M0'
        | inr hg' => exact List.Mem.tail b ((hmem g).2 ⟨hg', ne⟩)

/-- **Sums over duplicate-free lists depend only on the members.** -/
theorem sum_eq : ∀ L : List (Int × Int), ND L → ∀ M : List (Int × Int), ND M → (∀ g, g ∈ L ↔ g ∈ M) → sumL L = sumL M
  | [], _, M, _, h => by
    rw [nil_of_empty M (fun g hg => nomatch ((h g).2 hg))]
  | a :: L, ND.cons ha hL, M, hM, h => by
    obtain ⟨M', hM', hs, hmem⟩ := remove a M hM ((h a).1 (List.Mem.head L))
    rw [hs]
    show add a (sumL L) = add a (sumL M')
    rw [sum_eq L hL M' hM' (fun g => ⟨fun hg => (hmem g).2 ⟨(h g).1 (List.Mem.tail a hg), fun eg => ha (eg ▸ hg)⟩,
      fun hg => by
        obtain ⟨hgM, ne⟩ := (hmem g).1 hg
        cases mem_cons_split ((h g).2 hgM) with
        | inl e => exact absurd e ne
        | inr h' => exact h'⟩)]

/-- **πρ′ ≠ π̄ρ̄′.** -/
theorem hard_ne (k : Nat) {p q : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hQ : ∀ d, d ∣ q → d = 1 ∨ d = q)
    (hp1 : 1 < p) (hpq : p ≠ q) (hd : ¬ IDv (p : Int) (4 * ((k + 2 : Nat) : Int) - 1)) (x y : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (ρ : Int × Int) (hρ : Nm ((k + 2 : Nat) : Int) ρ = (q : Int)) :
    mul ((k + 2 : Nat) : Int) (x, y) ρ ≠ mul ((k + 2 : Nat) : Int) (cj (x, y)) (cj ρ) := fun heq => by
  have hπ : Nm ((k + 2 : Nat) : Int) (x, y) = (p : Int) := hxy
  have hdv : Dv ((k + 2 : Nat) : Int) (x, y) (mul ((k + 2 : Nat) : Int) (cj (x, y)) (cj ρ)) := ⟨ρ, heq.symm⟩
  cases euclid_pi hP hp1 _ (x, y) hπ _ _ hdv with
  | inr h =>
    obtain ⟨γ, hγ⟩ := h
    obtain ⟨c, _, hqc⟩ := dv_norm k (x, y) γ (cj ρ) hγ hπ ((nm_cj _ ρ).trans hρ)
    cases hQ p ⟨c, hqc⟩ with
    | inl e1 => rw [e1] at hp1; exact Nat.lt_irrefl 1 hp1
    | inr e2 => exact hpq e2
  | inl h =>
    obtain ⟨γ, hγ⟩ := h
    obtain ⟨c, hc, hpc⟩ := dv_norm k (x, y) γ (cj (x, y)) hγ hπ ((nm_cj _ (x, y)).trans hπ)
    have hc1 : c = 1 := (Nat.eq_of_mul_eq_mul_left (Nat.lt_trans (Nat.succ_pos 0) hp1)
      ((Nat.mul_one p).trans hpc)).symm
    rw [hc1] at hc
    have fd := four_distinct hP hp1 _ x y hd hxy
    cases unit_of_norm1 k γ hc with
    | inl u =>
      rw [u, mul_one] at hγ
      exact fd.2.1 ⟨(congrArg Prod.fst hγ).symm, (congrArg Prod.snd hγ).symm⟩
    | inr u =>
      have e' : mul ((k + 2 : Nat) : Int) (x, y) (-1, 0) = neg (x, y) := by
        show ((mulA _ x y (-1) 0, mulB _ x y (-1) 0) : Int × Int) = (-x, -y)
        unfold mulA mulB; exact pair_eq (by lib_int) (by lib_int)
      rw [u, e'] at hγ
      exact fd.2.2.2.1 ⟨(congrArg Prod.fst hγ).symm, (congrArg Prod.snd hγ).symm⟩

/-- **a(pq) = a(p) a(q).** -/
theorem a_mult (k e : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) {p q : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hQ : ∀ d, d ∣ q → d = 1 ∨ d = q)
    (hp1 : 1 < p) (hq1 : 1 < q) (hpq : p ≠ q) (hpd : p ≠ e + 1) (hqd : q ≠ e + 1)
    (x y u v : Int) (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (huv : N ((k + 2 : Nat) : Int) u v = (q : Int))
    (hπ : Nrm (e + 1) ((k + 2 : Nat) : Int) (x, y)) (hρ : Nrm (e + 1) ((k + 2 : Nat) : Int) (u, v)) :
    aS k e (p * q) = mul ((k + 2 : Nat) : Int) (aS k e p) (aS k e q) := by
  have hD := prime_of_table h1 hp
  have hdp : ¬ IDv (p : Int) (4 * ((k + 2 : Nat) : Int) - 1) := by rw [hK]; exact p_ndvd_d hD hp1 hpd
  have hdq : ¬ IDv (q : Int) (4 * ((k + 2 : Nat) : Int) - 1) := by rw [hK]; exact p_ndvd_d hD hq1 hqd
  have hπN : Nm ((k + 2 : Nat) : Int) (x, y) = (p : Int) := hxy
  have hρN : Nm ((k + 2 : Nat) : Int) (u, v) = (q : Int) := huv
  have hπc : Nm ((k + 2 : Nat) : Int) (cj (x, y)) = (p : Int) := (nm_cj _ _).trans hxy
  have hρc : Nm ((k + 2 : Nat) : Int) (cj (u, v)) = (q : Int) := (nm_cj _ _).trans huv
  have nπc := nrm_cj _ hK (x, y) hπ
  have nρc := nrm_cj _ hK (u, v) hρ
  -- the four products
  have mem : ∀ g, g ∈ nrmL k e (p * q) ↔ g ∈ [mul ((k + 2 : Nat) : Int) (x, y) (u, v), mul ((k + 2 : Nat) : Int) (x, y) (cj (u, v)),
      mul ((k + 2 : Nat) : Int) (cj (x, y)) (u, v), mul ((k + 2 : Nat) : Int) (cj (x, y)) (cj (u, v))] := fun g => by
    refine (nrmL_iff k e (p * q) g).trans ⟨fun ⟨hg1, hg2⟩ => mem_of4 ?_, fun hg => ?_⟩
    · have side : ∀ π' : Int × Int, Nm ((k + 2 : Nat) : Int) π' = (p : Int) → Nrm (e + 1) ((k + 2 : Nat) : Int) π' →
          Dv ((k + 2 : Nat) : Int) π' g →
          g = mul ((k + 2 : Nat) : Int) π' (u, v) ∨ g = mul ((k + 2 : Nat) : Int) π' (cj (u, v)) := fun π' h1' h2' h3' => by
        obtain ⟨γ, hγ, hγN⟩ := cofactor k hp1 π' g h1' hg1 h3'
        have hγn : Nrm (e + 1) ((k + 2 : Nat) : Int) γ := nrm_cof e h1 hp hn hpm _ hK π' γ h2' (hγ ▸ hg2)
        cases split_two k e h1 hp hn hpm hK hQ hq1 u v huv hρ γ hγN hγn with
        | inl e1 => rw [hγ, e1]; exact Or.inl rfl
        | inr e2 => rw [hγ, e2]; exact Or.inr rfl
      cases divA hP hp1 _ (x, y) g (q : Int) hπN hg1 with
      | inl h =>
        cases side (x, y) hπN hπ h with
        | inl e1 => exact Or.inl e1
        | inr e2 => exact Or.inr (Or.inl e2)
      | inr h =>
        cases side (cj (x, y)) hπc nπc h with
        | inl e1 => exact Or.inr (Or.inr (Or.inl e1))
        | inr e2 => exact Or.inr (Or.inr (Or.inr e2))
    · have hnorm : ∀ a b : Int × Int, Nm ((k + 2 : Nat) : Int) a = (p : Int) → Nm ((k + 2 : Nat) : Int) b = (q : Int) →
          Nm ((k + 2 : Nat) : Int) (mul ((k + 2 : Nat) : Int) a b) = ((p * q : Nat) : Int) := fun a b ha hb => by
        rw [norm_mul', ha, hb]; rfl
      rcases mem_cons3 hg with e1 | e1 | e1 | e1 <;> rw [e1]
      · exact ⟨hnorm _ _ hπN hρN, nrm_mul hD _ hK _ _ hπ hρ⟩
      · exact ⟨hnorm _ _ hπN hρc, nrm_mul hD _ hK _ _ hπ nρc⟩
      · exact ⟨hnorm _ _ hπc hρN, nrm_mul hD _ hK _ _ nπc hρ⟩
      · exact ⟨hnorm _ _ hπc hρc, nrm_mul hD _ hK _ _ nπc nρc⟩
  -- distinctness
  have neρ := split_ne hQ hq1 _ u v hdq huv
  have neπ := split_ne hP hp1 _ x y hdp hxy
  have d12 : mul ((k + 2 : Nat) : Int) (x, y) (u, v) ≠ mul ((k + 2 : Nat) : Int) (x, y) (cj (u, v)) := fun h =>
    neρ (cancel_mul hp1 _ _ hπN _ _ h)
  have d13 : mul ((k + 2 : Nat) : Int) (x, y) (u, v) ≠ mul ((k + 2 : Nat) : Int) (cj (x, y)) (u, v) := fun h =>
    neπ (cancel_mul hq1 _ _ hρN _ _ (by rw [mul_comm _ (u, v), mul_comm _ (u, v)]; exact h))
  have d14 := hard_ne k hP hQ hp1 (fun e => hpq e) hdp x y hxy (u, v) hρN
  have d23 : mul ((k + 2 : Nat) : Int) (x, y) (cj (u, v)) ≠ mul ((k + 2 : Nat) : Int) (cj (x, y)) (u, v) := by
    have := hard_ne k hP hQ hp1 (fun e => hpq e) hdp x y hxy (cj (u, v)) hρc
    rw [cj_cj] at this; exact this
  have d24 : mul ((k + 2 : Nat) : Int) (x, y) (cj (u, v)) ≠ mul ((k + 2 : Nat) : Int) (cj (x, y)) (cj (u, v)) := fun h =>
    neπ (cancel_mul hq1 _ _ hρc _ _ (by rw [mul_comm _ (cj (u, v)), mul_comm _ (cj (u, v))]; exact h))
  have d34 : mul ((k + 2 : Nat) : Int) (cj (x, y)) (u, v) ≠ mul ((k + 2 : Nat) : Int) (cj (x, y)) (cj (u, v)) := fun h =>
    neρ (cancel_mul hp1 _ _ hπc _ _ h)
  have nd4 : ND [mul ((k + 2 : Nat) : Int) (x, y) (u, v), mul ((k + 2 : Nat) : Int) (x, y) (cj (u, v)),
      mul ((k + 2 : Nat) : Int) (cj (x, y)) (u, v), mul ((k + 2 : Nat) : Int) (cj (x, y)) (cj (u, v))] := by
    refine ND.cons (fun h => ?_) (ND.cons (fun h => ?_) (ND.cons (fun h => ?_) (ND.cons (fun h => nomatch h) ND.nil)))
    · rcases mem_cons_split h with e1 | h
      · exact d12 e1
      rcases mem_cons_split h with e1 | h
      · exact d13 e1
      rcases mem_cons_split h with e1 | h
      · exact d14 e1
      exact nomatch h
    · rcases mem_cons_split h with e1 | h
      · exact d23 e1
      rcases mem_cons_split h with e1 | h
      · exact d24 e1
      exact nomatch h
    · rcases mem_cons_split h with e1 | h
      · exact d34 e1
      exact nomatch h
  have hs := sum_eq _ (nd_nrmL k e (p * q)) _ nd4 mem
  show sumL (nrmL k e (p * q)) = _
  rw [hs, a_split k e h1 hp hn hpm hK hP hp1 hpd x y hxy hπ, a_split k e h1 hp hn hpm hK hQ hq1 hqd u v huv hρ]
  show add (mul _ (x, y) (u, v)) (add (mul _ (x, y) (u + v, -v)) (add (mul _ (x + y, -y) (u, v))
      (add (mul _ (x + y, -y) (u + v, -v)) (0, 0)))) = mul _ (2 * x + y, 0) (2 * u + v, 0)
  dsimp only [mul, add]
  unfold mulA mulB
  exact pair_eq (by lib_int) (by lib_int)

end LibApq

#print axioms LibApq.mul_cj_self
#print axioms LibApq.divA
#print axioms LibApq.cofactor
#print axioms LibApq.nrm_cof
#print axioms LibApq.remove
#print axioms LibApq.sum_eq
#print axioms LibApq.hard_ne
#print axioms LibApq.a_mult

#print axioms LibApq.nm_cj
#print axioms LibApq.dv_norm
#print axioms LibApq.mem_cons3
#print axioms LibApq.mem_of4
