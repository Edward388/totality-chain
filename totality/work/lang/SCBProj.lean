/-
  lang/SCBProj — SC_MAP step S11-B2: the standard conjecture B for projective space ℙ^n, on correspondences acting on
  cohomology (lang/SCBDef). H^*(ℙ^n) has the basis e_0, …, e_n with e_k ∈ H^(2k); a class is v : ℕ → R (v k the
  coefficient of e_k), L is the shift e_k ↦ e_(k+1) (shiftL; L e_n = 0 since e_(n+1) is outside the basis), v ∈ H^i
  means v k = 0 unless 2k = i (degP), and ε = [pt × ℙ^n]_* sends e_n to e_0 and the other e_k to 0 (epsP). With
      AlgClosed, DiagAx, LAx (SCBDef, S4 parts) and  ε algebraic  (the class of pt × ℙ^n, S8)
  as hypotheses, B(ℙ^n) holds:                                                                       (b_proj)
      for i = 2a ≤ n:  L^a ∘ ε ∘ L^a inverts L^(n−i) on H^i (it maps e_(n−a) to e_a, lang/SCProjSp);
      for odd i:       H^i = 0 and the diagonal does.
    shiftL, epsP, degP, projC, lpow_shift, lpow_at, lpow_low, lpow_zero, tri, le_dest, add_sub', parity, half', ne_succ_add, two_ne,
    unit_val, b_proj
  Lean 4 core plus lang/SCBDef; proofs by hand (lib_nat), no axioms.
-/
import lang.SCBDef
import lib.Semi

namespace SCBProj

open LibSemi LibSum SCKun SCBDef

section
variable {R : Type} (K : CSemi R)

/-- the Lefschetz operator of ℙ^n: e_k ↦ e_(k+1). -/
def shiftL (v : Nat → R) : Nat → R
  | 0 => K.zero
  | j + 1 => v j

/-- ε = [pt × ℙ^n]_*: e_n ↦ e_0, e_k ↦ 0 (k < n). -/
def epsP (n : Nat) (v : Nat → R) : Nat → R
  | 0 => v n
  | _ + 1 => K.zero

/-- v ∈ H^i(ℙ^n). -/
def degP (i : Nat) (v : Nat → R) : Prop := ∀ k, (2 * k = i → False) → v k = K.zero

/-- the correspondence data of ℙ^n (Poincaré matrix P and algebraic Künneth matrices Alg given). -/
def projC (n : Nat) (P : Nat → Nat → R) (Alg : (Nat → Nat → R) → Prop) : CorrData R where
  n := n + 1
  P := P
  Alg := Alg
  L := shiftL K
  Deg := degP K
  d := n

variable (n : Nat) (P : Nat → Nat → R) (Alg : (Nat → Nat → R) → Prop)

theorem lpow_shift (v : Nat → R) (j : Nat) : ∀ s, Lpow (projC K n P Alg) s v (j + s) = v j
  | 0 => rfl
  | s + 1 => lpow_shift v j s

theorem lpow_at (v : Nat → R) : ∀ s, Lpow (projC K n P Alg) s v s = v 0
  | 0 => rfl
  | s + 1 => lpow_at v s

theorem lpow_low (v : Nat → R) : ∀ s j, j < s → Lpow (projC K n P Alg) s v j = K.zero
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ => rfl
  | s + 1, j + 1, h => lpow_low v s j (Nat.lt_of_succ_lt_succ h)

theorem lpow_zero (v : Nat → R) (hv : ∀ k, v k = K.zero) : ∀ s k, Lpow (projC K n P Alg) s v k = K.zero
  | 0, k => hv k
  | _ + 1, 0 => rfl
  | s + 1, k + 1 => lpow_zero v hv s k

end

theorem tri : ∀ a b : Nat, a < b ∨ a = b ∨ Exists fun j => a = b + j + 1
  | 0, 0 => Or.inr (Or.inl rfl)
  | 0, _ + 1 => Or.inl (Nat.succ_pos _)
  | a + 1, 0 => Or.inr (Or.inr ⟨a, (by lib_nat : a + 1 = 0 + a + 1)⟩)
  | a + 1, b + 1 =>
    match tri a b with
    | Or.inl h => Or.inl (Nat.succ_lt_succ h)
    | Or.inr (Or.inl h) => Or.inr (Or.inl (congrArg Nat.succ h))
    | Or.inr (Or.inr ⟨j, h⟩) => Or.inr (Or.inr ⟨j, by rw [h]; lib_nat⟩)

theorem le_dest : ∀ (i d : Nat), i ≤ d → Exists fun r => d = i + r
  | 0, d, _ => ⟨d, (by lib_nat : d = 0 + d)⟩
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | i + 1, d + 1, h =>
    match le_dest i d (Nat.le_of_succ_le_succ h) with
    | ⟨r, e⟩ => ⟨r, by rw [e]; lib_nat⟩

theorem add_sub' : ∀ (i r : Nat), i + r - i = r
  | 0, r => (congrArg (fun x => x - 0) (by lib_nat : 0 + r = r)).trans rfl
  | i + 1, r => by
    have e : i + 1 + r = (i + r) + 1 := by lib_nat
    rw [e, Nat.succ_sub_succ]
    exact add_sub' i r

theorem parity : ∀ n : Nat, Exists fun k => n = 2 * k ∨ n = 2 * k + 1
  | 0 => ⟨0, Or.inl rfl⟩
  | n + 1 =>
    match parity n with
    | ⟨k, Or.inl h⟩ => ⟨k, Or.inr (congrArg Nat.succ h)⟩
    | ⟨k, Or.inr h⟩ => ⟨k + 1, Or.inl (by rw [h]; lib_nat)⟩

theorem half' : ∀ (a b : Nat), 2 * a = 2 * b → a = b
  | 0, 0, _ => rfl
  | 0, b + 1, h => Nat.noConfusion ((by lib_nat : (0 : Nat) = 2 * 0).trans (h.trans (by lib_nat : 2 * (b + 1) = 2 * b + 1 + 1)))
  | a + 1, 0, h => Nat.noConfusion ((by lib_nat : 2 * a + 1 + 1 = 2 * (a + 1)).trans (h.trans (by lib_nat : 2 * 0 = 0)))
  | a + 1, b + 1, h => by
    have h1 : 2 * a + 1 + 1 = 2 * b + 1 + 1 := (by lib_nat : 2 * a + 1 + 1 = 2 * (a + 1)).trans (h.trans (by lib_nat))
    rw [half' a b (Nat.succ.inj (Nat.succ.inj h1))]

theorem ne_succ_add : ∀ (a j : Nat), j + 1 + a = a → False
  | 0, _, h => Nat.noConfusion h
  | a + 1, j, h => ne_succ_add a j (Nat.succ.inj h)

theorem two_ne : ∀ (k a : Nat), 2 * k = 2 * a + 1 → False
  | 0, _, h => Nat.noConfusion ((by lib_nat : (0 : Nat) = 2 * 0).trans h)
  | k + 1, 0, h => Nat.noConfusion (Nat.succ.inj ((by lib_nat : 2 * k + 1 + 1 = 2 * (k + 1)).trans h))
  | k + 1, a + 1, h => two_ne k a (Nat.succ.inj (Nat.succ.inj ((by lib_nat : 2 * k + 1 + 1 = 2 * (k + 1)).trans (h.trans (by lib_nat)))))

section
variable {R : Type} (K : CSemi R) (n : Nat) (P : Nat → Nat → R) (Alg : (Nat → Nat → R) → Prop)

/-- **L^a ε L^a maps L^r e_a to e_a**: for v ∈ H^(2a) and n = 2a + r. -/
theorem unit_val (a r : Nat) (hn : n = 2 * a + r) (v : Nat → R) (hv : degP K (2 * a) v) (k : Nat) :
    Lpow (projC K n P Alg) a (epsP K n (Lpow (projC K n P Alg) a (Lpow (projC K n P Alg) r v))) k = v k := by
  have hv' : ∀ k, (k = a → False) → v k = K.zero := fun k hk => hv k (fun e => hk (half' k a e))
  cases tri k a with
  | inl hlt =>
    rw [lpow_low K n P Alg _ a k hlt]
    exact (hv' k (fun e => Nat.lt_irrefl a (e ▸ hlt))).symm
  | inr h2 =>
    cases h2 with
    | inl e =>
      rw [e, lpow_at K n P Alg _ a]
      show Lpow (projC K n P Alg) a (Lpow (projC K n P Alg) r v) n = v a
      have hn' : n = a + r + a := hn.trans (by lib_nat)
      exact (congrArg (Lpow (projC K n P Alg) a (Lpow (projC K n P Alg) r v)) hn').trans
        ((lpow_shift K n P Alg _ (a + r) a).trans (lpow_shift K n P Alg v a r))
    | inr h3 =>
      obtain ⟨j, e⟩ := h3
      rw [e, (by lib_nat : a + j + 1 = (j + 1) + a), lpow_shift K n P Alg _ (j + 1) a]
      exact (hv' (j + 1 + a) (ne_succ_add a j)).symm

/-- **B(ℙ^n)**, with the S4 parts and the algebraicity of [pt × ℙ^n] as hypotheses. -/
theorem b_proj (hC : AlgClosed K (projC K n P Alg)) (hD : DiagAx K (projC K n P Alg)) (hL : LAx K (projC K n P Alg))
    (hE : AlgOp K (projC K n P Alg) (epsP K n)) : LefB K (projC K n P Alg) := by
  intro i hi
  obtain ⟨r, hr⟩ := le_dest i n hi
  have hsub : (projC K n P Alg).d - i = r := by
    show n - i = r
    rw [hr]
    exact add_sub' i r
  obtain ⟨a, ha⟩ := parity i
  cases ha with
  | inl he =>
    have hf : AlgOp K (projC K n P Alg) (fun v => Lpow (projC K n P Alg) a (epsP K n (Lpow (projC K n P Alg) a v))) :=
      algOp_comp K _ hC _ _ (algOp_comp K _ hC _ _ (algOp_Lpow K _ hC hD hL a) hE) (algOp_Lpow K _ hC hD hL a)
    obtain ⟨κ, hκ, eκ⟩ := hf
    refine ⟨κ, hκ, fun v hv k hk => ?_⟩
    rw [hsub, eκ _ k hk]
    rw [he] at hv hr
    exact unit_val K n P Alg a r hr v hv k
  | inr ho =>
    obtain ⟨κ, hκ, eκ⟩ := hD
    refine ⟨κ, hκ, fun v hv k hk => ?_⟩
    have hz : ∀ k, v k = K.zero := fun k => hv k (fun e => two_ne k a (e.trans ho))
    rw [eκ _ k hk, lpow_zero K n P Alg v hz, hz]

end

end SCBProj

#print axioms SCBProj.shiftL
#print axioms SCBProj.epsP
#print axioms SCBProj.degP
#print axioms SCBProj.projC
#print axioms SCBProj.lpow_shift
#print axioms SCBProj.lpow_at
#print axioms SCBProj.lpow_low
#print axioms SCBProj.lpow_zero
#print axioms SCBProj.tri
#print axioms SCBProj.le_dest
#print axioms SCBProj.add_sub'
#print axioms SCBProj.parity
#print axioms SCBProj.half'
#print axioms SCBProj.ne_succ_add
#print axioms SCBProj.two_ne
#print axioms SCBProj.unit_val
#print axioms SCBProj.b_proj
