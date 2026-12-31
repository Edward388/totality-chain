/-
  lib/ASq.lean — T46 shared library (G2448, for agent1 T48 (Hecke relation at p²)):
  for a split prime p ≠ d with normalized π = (x, y) of norm p:
    not_dv_cj     π ∤ π̄
    sq_ne         π² ≠ π̄²
    a_sq          a(p²) = a(p)² − (p, 0)      (normalized elements of norm p²: π², ππ̄, π̄²)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ApqMult

namespace LibASq
open LibInt LibGcd LibNormPiA LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibNrmDec LibNormList
  LibNormSplit LibASum LibHeckeS LibFactorO LibEuclidO LibNormFactor LibPrimeRepCount LibInertPow LibInertA LibPiDvd
  LibApq

/-- **π does not divide π̄.** -/
theorem not_dv_cj (k : Nat) {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp1 : 1 < p)
    (hd : ¬ IDv (p : Int) (4 * ((k + 2 : Nat) : Int) - 1)) (x y : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) : ¬ Dv ((k + 2 : Nat) : Int) (x, y) (cj (x, y)) := fun h => by
  have hπ : Nm ((k + 2 : Nat) : Int) (x, y) = (p : Int) := hxy
  obtain ⟨γ, hγ⟩ := h
  obtain ⟨c, hc, hpc⟩ := dv_norm k (x, y) γ (cj (x, y)) hγ hπ ((nm_cj _ (x, y)).trans hπ)
  have hc1 : c = 1 := (Nat.eq_of_mul_eq_mul_left (Nat.lt_trans (Nat.succ_pos 0) hp1) ((Nat.mul_one p).trans hpc)).symm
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

theorem sq_ne (k : Nat) {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp1 : 1 < p)
    (hd : ¬ IDv (p : Int) (4 * ((k + 2 : Nat) : Int) - 1)) (x y : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) :
    mul ((k + 2 : Nat) : Int) (x, y) (x, y) ≠ mul ((k + 2 : Nat) : Int) (cj (x, y)) (cj (x, y)) := fun heq => by
  have hπ : Nm ((k + 2 : Nat) : Int) (x, y) = (p : Int) := hxy
  have hdv : Dv ((k + 2 : Nat) : Int) (x, y) (mul ((k + 2 : Nat) : Int) (cj (x, y)) (cj (x, y))) := ⟨(x, y), heq.symm⟩
  cases euclid_pi hP hp1 _ (x, y) hπ _ _ hdv with
  | inl h => exact not_dv_cj k hP hp1 hd x y hxy h
  | inr h => exact not_dv_cj k hP hp1 hd x y hxy h

theorem mem_cons3' {α : Type} {g a b c : α} (h : g ∈ [a, b, c]) : g = a ∨ g = b ∨ g = c := by
  cases mem_cons_split h with
  | inl e => exact Or.inl e
  | inr h =>
    cases mem_cons_split h with
    | inl e => exact Or.inr (Or.inl e)
    | inr h =>
      cases mem_cons_split h with
      | inl e => exact Or.inr (Or.inr e)
      | inr h => exact absurd h (fun h => nomatch h)

theorem mem_of3 {α : Type} {g a b c : α} (h : g = a ∨ g = b ∨ g = c) : g ∈ [a, b, c] := by
  rcases h with e | e | e <;> rw [e]
  · exact List.Mem.head _
  · exact List.Mem.tail _ (List.Mem.head _)
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))

/-- **a(p²) = a(p)² − p.** -/
theorem a_sq (k e : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) {p : Nat}
    (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp1 : 1 < p) (hpd : p ≠ e + 1) (x y : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (hπ : Nrm (e + 1) ((k + 2 : Nat) : Int) (x, y)) :
    aS k e (p * p) = add (mul ((k + 2 : Nat) : Int) (aS k e p) (aS k e p)) (-(p : Int), 0) := by
  have hD := prime_of_table h1 hp
  have hdp : ¬ IDv (p : Int) (4 * ((k + 2 : Nat) : Int) - 1) := by rw [hK]; exact p_ndvd_d hD hp1 hpd
  have hπN : Nm ((k + 2 : Nat) : Int) (x, y) = (p : Int) := hxy
  have hπc : Nm ((k + 2 : Nat) : Int) (cj (x, y)) = (p : Int) := (nm_cj _ _).trans hxy
  have nπc := nrm_cj _ hK (x, y) hπ
  have mem : ∀ g, g ∈ nrmL k e (p * p) ↔ g ∈ [mul ((k + 2 : Nat) : Int) (x, y) (x, y),
      mul ((k + 2 : Nat) : Int) (x, y) (cj (x, y)), mul ((k + 2 : Nat) : Int) (cj (x, y)) (cj (x, y))] := fun g => by
    refine (nrmL_iff k e (p * p) g).trans ⟨fun ⟨hg1, hg2⟩ => mem_of3 ?_, fun hg => ?_⟩
    · have side : ∀ π' : Int × Int, Nm ((k + 2 : Nat) : Int) π' = (p : Int) → Nrm (e + 1) ((k + 2 : Nat) : Int) π' →
          Dv ((k + 2 : Nat) : Int) π' g →
          g = mul ((k + 2 : Nat) : Int) π' (x, y) ∨ g = mul ((k + 2 : Nat) : Int) π' (cj (x, y)) := fun π' h1' h2' h3' => by
        obtain ⟨γ, hγ, hγN⟩ := cofactor k hp1 π' g h1' hg1 h3'
        have hγn : Nrm (e + 1) ((k + 2 : Nat) : Int) γ := nrm_cof e h1 hp hn hpm _ hK π' γ h2' (hγ ▸ hg2)
        cases split_two k e h1 hp hn hpm hK hP hp1 x y hxy hπ γ hγN hγn with
        | inl e1 => rw [hγ, e1]; exact Or.inl rfl
        | inr e2 => rw [hγ, e2]; exact Or.inr rfl
      cases divA hP hp1 _ (x, y) g (p : Int) hπN hg1 with
      | inl h =>
        cases side (x, y) hπN hπ h with
        | inl e1 => exact Or.inl e1
        | inr e2 => exact Or.inr (Or.inl e2)
      | inr h =>
        cases side (cj (x, y)) hπc nπc h with
        | inl e1 => rw [mul_comm] at e1; exact Or.inr (Or.inl e1)
        | inr e2 => exact Or.inr (Or.inr e2)
    · have hnorm : ∀ a b : Int × Int, Nm ((k + 2 : Nat) : Int) a = (p : Int) → Nm ((k + 2 : Nat) : Int) b = (p : Int) →
          Nm ((k + 2 : Nat) : Int) (mul ((k + 2 : Nat) : Int) a b) = ((p * p : Nat) : Int) := fun a b ha hb => by
        rw [norm_mul', ha, hb]; rfl
      rcases mem_cons3' hg with e1 | e1 | e1 <;> rw [e1]
      · exact ⟨hnorm _ _ hπN hπN, nrm_mul hD _ hK _ _ hπ hπ⟩
      · exact ⟨hnorm _ _ hπN hπc, nrm_mul hD _ hK _ _ hπ nπc⟩
      · exact ⟨hnorm _ _ hπc hπc, nrm_mul hD _ hK _ _ nπc nπc⟩
  have neπ := split_ne hP hp1 _ x y hdp hxy
  have d12 : mul ((k + 2 : Nat) : Int) (x, y) (x, y) ≠ mul ((k + 2 : Nat) : Int) (x, y) (cj (x, y)) := fun h =>
    neπ (cancel_mul hp1 _ _ hπN _ _ h)
  have d13 := sq_ne k hP hp1 hdp x y hxy
  have d23 : mul ((k + 2 : Nat) : Int) (x, y) (cj (x, y)) ≠ mul ((k + 2 : Nat) : Int) (cj (x, y)) (cj (x, y)) := fun h =>
    neπ (cancel_mul hp1 _ _ hπc _ _ (by rw [mul_comm _ (cj (x, y)) (x, y)]; exact h))
  have nd3 : ND [mul ((k + 2 : Nat) : Int) (x, y) (x, y), mul ((k + 2 : Nat) : Int) (x, y) (cj (x, y)),
      mul ((k + 2 : Nat) : Int) (cj (x, y)) (cj (x, y))] := by
    refine ND.cons (fun h => ?_) (ND.cons (fun h => ?_) (ND.cons (fun h => nomatch h) ND.nil))
    · rcases mem_cons_split h with e1 | h
      · exact d12 e1
      rcases mem_cons_split h with e1 | h
      · exact d13 e1
      exact nomatch h
    · rcases mem_cons_split h with e1 | h
      · exact d23 e1
      exact nomatch h
  have hs := sum_eq _ (nd_nrmL k e (p * p)) _ nd3 mem
  show sumL (nrmL k e (p * p)) = _
  rw [hs, a_split k e h1 hp hn hpm hK hP hp1 hpd x y hxy hπ, ← hxy]
  show add (mul _ (x, y) (x, y)) (add (mul _ (x, y) (x + y, -y)) (add (mul _ (x + y, -y) (x + y, -y)) (0, 0))) =
    add (mul _ (2 * x + y, 0) (2 * x + y, 0)) (-N ((k + 2 : Nat) : Int) x y, 0)
  dsimp only [mul, add]
  unfold mulA mulB N
  exact pair_eq (by lib_int) (by lib_int)

end LibASq

#print axioms LibASq.not_dv_cj
#print axioms LibASq.sq_ne
#print axioms LibASq.a_sq

#print axioms LibASq.mem_cons3'
#print axioms LibASq.mem_of3
