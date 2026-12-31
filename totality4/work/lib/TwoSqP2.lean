/-
  lib/TwoSqP2.lean — T46 shared library (G1515c, Jacobi's two-square formula): the prime 2, Q(2n) = Q(n).

  Multiplication by 1 + i followed by rotation into the quarter plane:
    sig (u, v) = (u − v, u + v) if v < u,  (u + v, v − u) otherwise      (u² + v² = n  ↦  a² + b² = 2n)
    tau (a, b) = ((a + b)/2, (b − a)/2) if a ≤ b,  ((a − b)/2, (a + b)/2) otherwise
    sig_spec, tau_spec   mutually inverse on the solution sets (u ≥ 1, a ≥ 1)
    Qb_QP                Qb as a single indexed count
    Q_two                Q(2n) = Q(n)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CountBij

namespace LibTwoSqP2
open LibMod LibSumScale LibTwoSqCount LibTwoSqP3 LibCountBij

theorem sub_left : ∀ v d : Nat, v + d - v = d
  | 0, d => by rw [Nat.zero_add]; rfl
  | v + 1, d => by rw [show v + 1 + d = (v + d) + 1 by lib_nat, Nat.succ_sub_succ]; exact sub_left v d

theorem half (w : Nat) : dv 2 (w + w) = w :=
  (md_unique (n := 2) (a := w + w) (q := w) (r := 0) (by decide) (by lib_nat)).2

theorem le_sq (x : Nat) : x ≤ x * x := by
  cases x with
  | zero => exact Nat.le_refl 0
  | succ x' => exact Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ x')

theorem blt_true {v u : Nat} (h : v < u) : Nat.blt v u = true := Nat.ble_eq_true_of_le h

theorem blt_false {v u : Nat} (h : u ≤ v) : Nat.blt v u = false := by
  cases e : Nat.blt v u
  · rfl
  · exact absurd (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true e) h) (Nat.lt_irrefl v)

theorem ble_true {a b : Nat} (h : a ≤ b) : Nat.ble a b = true := Nat.ble_eq_true_of_le h

theorem ble_false {a b : Nat} (h : b < a) : Nat.ble a b = false := by
  cases e : Nat.ble a b
  · rfl
  · exact absurd (Nat.lt_of_le_of_lt (Nat.le_of_ble_eq_true e) h) (Nat.lt_irrefl a)

def sig (u v : Nat) : Nat × Nat := cond (Nat.blt v u) (u - v, u + v) (u + v, v - u)

def tau (a b : Nat) : Nat × Nat := cond (Nat.ble a b) (dv 2 (a + b), dv 2 (b - a)) (dv 2 (a - b), dv 2 (a + b))

/-- parity: a² + (a + e)² even forces e even -/
theorem even_gap {a e n : Nat} (h : a * a + (a + e) * (a + e) = n + n) : ∃ w, e = w + w := by
  have sp := spec 2 e
  have hr := md_lt (n := 2) (by decide) e
  generalize dv 2 e = w at sp
  generalize md 2 e = r at sp hr
  cases r with
  | zero => exact ⟨w, by rw [sp]; lib_nat⟩
  | succ r' =>
    cases r' with
    | succ r'' => exact absurd hr (by intro h'; exact Nat.lt_irrefl 2 (Nat.lt_of_le_of_lt (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le r''))) h'))
    | zero =>
      exfalso
      subst sp
      have h1 := (md_unique (n := 2) (a := n + n) (q := n) (r := 0) (by decide) (by lib_nat)).1
      rw [← h] at h1
      have h2 := (md_unique (n := 2) (a := a * a + (a + (2 * w + 1)) * (a + (2 * w + 1)))
        (q := a * a + 2 * a * w + a + 2 * w * w + 2 * w) (r := 1) (by decide) (by lib_nat)).1
      rw [h1] at h2
      exact Nat.noConfusion h2

theorem sig_spec {u v n : Nat} (hu : 1 ≤ u) (h : u * u + v * v = n) :
    1 ≤ (sig u v).1 ∧ (sig u v).1 * (sig u v).1 + (sig u v).2 * (sig u v).2 = n + n ∧ tau (sig u v).1 (sig u v).2 = (u, v) := by
  cases Nat.lt_or_ge v u with
  | inl hl =>
    obtain ⟨d, hd⟩ := LibHeckeRel.ex_add (Nat.le_of_lt hl)
    have hd' : u = v + d := by rw [hd]; lib_nat
    have d1 : 1 ≤ d := by
      cases d with
      | zero => rw [Nat.add_zero] at hd'; subst hd'; exact absurd hl (Nat.lt_irrefl u)
      | succ d' => exact Nat.succ_le_succ (Nat.zero_le d')
    subst hd'
    unfold sig
    rw [blt_true hl, sub_left]
    refine ⟨d1, by show d * d + (v + d + v) * (v + d + v) = n + n; rw [← h]; lib_nat, ?_⟩
    show cond (Nat.ble d (v + d + v)) (dv 2 (d + (v + d + v)), dv 2 (v + d + v - d)) _ = (v + d, v)
    rw [ble_true (by rw [show v + d + v = d + (v + v) by lib_nat]; exact Nat.le_add_right d _)]
    show (dv 2 (d + (v + d + v)), dv 2 (v + d + v - d)) = (v + d, v)
    rw [show d + (v + d + v) = (v + d) + (v + d) by lib_nat, half, show v + d + v = d + (v + v) by lib_nat, sub_left, half]
  | inr hg =>
    obtain ⟨e, he⟩ := LibHeckeRel.ex_add hg
    have he' : v = u + e := by rw [he]; lib_nat
    subst he'
    unfold sig
    rw [blt_false hg, sub_left]
    refine ⟨Nat.le_trans hu (Nat.le_add_right u _), by show (u + (u + e)) * (u + (u + e)) + e * e = n + n; rw [← h]; lib_nat, ?_⟩
    show cond (Nat.ble (u + (u + e)) e) _ (dv 2 (u + (u + e) - e), dv 2 (u + (u + e) + e)) = (u, u + e)
    rw [ble_false (by rw [show u + (u + e) = e + (u + u) by lib_nat]; exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le hu (Nat.le_add_right u u)))]
    show (dv 2 (u + (u + e) - e), dv 2 (u + (u + e) + e)) = (u, u + e)
    rw [show u + (u + e) = e + (u + u) by lib_nat, sub_left, half,
      show e + (u + u) + e = (u + e) + (u + e) by lib_nat, half]

theorem tau_spec {a b n : Nat} (ha : 1 ≤ a) (h : a * a + b * b = n + n) :
    1 ≤ (tau a b).1 ∧ (tau a b).1 * (tau a b).1 + (tau a b).2 * (tau a b).2 = n ∧ sig (tau a b).1 (tau a b).2 = (a, b) := by
  cases Nat.lt_or_ge b a with
  | inr hg =>
    obtain ⟨e, he⟩ := LibHeckeRel.ex_add hg
    have he' : b = a + e := by rw [he]; lib_nat
    subst he'
    obtain ⟨w, hw⟩ := even_gap h
    subst hw
    unfold tau
    rw [ble_true hg, show a + (a + (w + w)) = (a + w) + (a + w) by lib_nat, half, sub_left, half]
    refine ⟨Nat.le_trans ha (Nat.le_add_right a w), ?_, ?_⟩
    · show (a + w) * (a + w) + w * w = n
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by decide)
      rw [show 2 * n = n + n by lib_nat, ← h]; lib_nat
    · show cond (Nat.blt w (a + w)) _ _ = (a, a + (w + w))
      rw [blt_true (by rw [show a + w = w + a by lib_nat]; exact Nat.lt_add_of_pos_right ha)]
      show (a + w - w, a + w + w) = (a, a + (w + w))
      rw [show a + w = w + a by lib_nat, sub_left, show w + a + w = a + (w + w) by lib_nat]
  | inl hl =>
    obtain ⟨e, he⟩ := LibHeckeRel.ex_add (Nat.le_of_lt hl)
    have he' : a = b + e := by rw [he]; lib_nat
    subst he'
    obtain ⟨w, hw⟩ := even_gap (a := b) (e := e) (n := n) (by rw [← h]; lib_nat)
    subst hw
    have w1 : 1 ≤ w := by
      cases w with
      | zero => rw [show b + (0 + 0) = b by lib_nat] at hl; exact absurd hl (Nat.lt_irrefl b)
      | succ w' => exact Nat.succ_le_succ (Nat.zero_le w')
    unfold tau
    rw [ble_false hl, sub_left, half, show b + (w + w) + b = (b + w) + (b + w) by lib_nat, half]
    refine ⟨w1, ?_, ?_⟩
    · show w * w + (b + w) * (b + w) = n
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by decide)
      rw [show 2 * n = n + n by lib_nat, ← h]; lib_nat
    · show cond (Nat.blt (b + w) w) _ _ = (b + (w + w), b)
      rw [blt_false (by rw [show b + w = w + b by lib_nat]; exact Nat.le_add_right w b)]
      show (w + (b + w), b + w - w) = (b + (w + w), b)
      rw [show b + w = w + b by lib_nat, sub_left, show w + (w + b) = b + (w + w) by lib_nat]

def P (n L i : Nat) : Bool := !(Nat.beq (dv L i) 0) && Nat.beq (dv L i * dv L i + md L i * md L i) n

theorem Qb_QP (n L : Nat) (hL : 0 < L) : Qb n L = S1 (fun i => cond (P n L i) 1 0) (L * L) := by
  unfold Qb
  rw [S1_ext _ (fun a => S1 (fun b => cond (!(Nat.beq a 0) && Nat.beq (a * a + b * b) n) 1 0) L) L (fun a _ => by
    cases e : Nat.beq a 0
    · rfl
    · show 0 = S1 (fun b => cond (!true && Nat.beq (a * a + b * b) n) 1 0) L
      exact ((S1_ext _ (fun _ => 0) L (fun _ _ => rfl)).trans (S1_zero_fn L)).symm)]
  exact S1_pair L hL _ L

theorem P_true {n L i : Nat} (h : P n L i = true) : 1 ≤ dv L i ∧ dv L i * dv L i + md L i * md L i = n := by
  unfold P at h
  cases e1 : Nat.beq (dv L i) 0 <;> cases e2 : Nat.beq (dv L i * dv L i + md L i * md L i) n <;> rw [e1, e2] at h
  · exact Bool.noConfusion h
  · exact ⟨Nat.pos_of_ne_zero (Nat.ne_of_beq_eq_false e1), Nat.eq_of_beq_eq_true e2⟩
  · exact Bool.noConfusion h
  · exact Bool.noConfusion h

theorem dec {L a b : Nat} (hb : b < L) : dv L (L * a + b) = a ∧ md L (L * a + b) = b := by
  have h := md_unique (n := L) (a := L * a + b) (q := a) (r := b) hb rfl
  exact ⟨h.2, h.1⟩

theorem P_mk {n L a b : Nat} (ha : 1 ≤ a) (h : a * a + b * b = n) (hb : b < L) : P n L (L * a + b) = true := by
  unfold P
  rw [(dec hb).1, (dec hb).2, LibTwoSqP3.beq_false_of_ne (Nat.ne_of_gt ha), h, LibMod.beq_self]
  rfl

theorem enc_lt {L a b : Nat} (ha : a < L) (hb : b < L) : L * a + b < L * L :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb (L * a)) (by rw [show L * a + L = L * (a + 1) by lib_nat]; exact Nat.mul_le_mul_left L ha)

theorem lt_of_sq {x m : Nat} (h : x * x ≤ m) : x < m + 1 := Nat.lt_succ_of_le (Nat.le_trans (le_sq x) h)

theorem Q_two (n : Nat) : Q (n + n) = Q n := by
  rw [Q_Qb, Q_Qb, Qb_QP _ _ (Nat.zero_lt_succ _), Qb_QP _ _ (Nat.zero_lt_succ _)]
  symm
  refine count_bij _ _ (P n (n + 1)) (P (n + n) (n + n + 1))
    (fun i => (n + n + 1) * (sig (dv (n + 1) i) (md (n + 1) i)).1 + (sig (dv (n + 1) i) (md (n + 1) i)).2)
    (fun j => (n + 1) * (tau (dv (n + n + 1) j) (md (n + n + 1) j)).1 + (tau (dv (n + n + 1) j) (md (n + n + 1) j)).2)
    (fun i _ hp => ?_) (fun j _ hq => ?_) (fun j _ hq => ?_) (fun i _ hp => ?_)
  · obtain ⟨hu, hn⟩ := P_true hp
    obtain ⟨ha, hab, _⟩ := sig_spec hu hn
    have hA := lt_of_sq (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hab))
    have hB := lt_of_sq (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq hab))
    exact ⟨enc_lt hA hB, P_mk ha hab hB⟩
  · obtain ⟨ha, hn⟩ := P_true hq
    obtain ⟨hu, huv, _⟩ := tau_spec ha hn
    have hU := lt_of_sq (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq huv))
    have hV := lt_of_sq (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq huv))
    exact ⟨enc_lt hU hV, P_mk hu huv hV⟩
  · obtain ⟨ha, hn⟩ := P_true hq
    obtain ⟨_, huv, hsig⟩ := tau_spec ha hn
    have hV := lt_of_sq (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq huv))
    show (n + n + 1) * (sig (dv (n + 1) _) (md (n + 1) _)).1 + (sig (dv (n + 1) _) (md (n + 1) _)).2 = j
    rw [(dec hV).1, (dec hV).2, hsig]
    exact (spec (n + n + 1) j).symm
  · obtain ⟨hu, hn⟩ := P_true hp
    obtain ⟨_, hab, htau⟩ := sig_spec hu hn
    have hB := lt_of_sq (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq hab))
    show (n + 1) * (tau (dv (n + n + 1) _) (md (n + n + 1) _)).1 + (tau (dv (n + n + 1) _) (md (n + n + 1) _)).2 = i
    rw [(dec hB).1, (dec hB).2, htau]
    exact (spec (n + 1) i).symm

end LibTwoSqP2

#print axioms LibTwoSqP2.sub_left
#print axioms LibTwoSqP2.half
#print axioms LibTwoSqP2.even_gap
#print axioms LibTwoSqP2.sig_spec
#print axioms LibTwoSqP2.tau_spec
#print axioms LibTwoSqP2.Qb_QP
#print axioms LibTwoSqP2.Q_two

#print axioms LibTwoSqP2.le_sq
#print axioms LibTwoSqP2.blt_true
#print axioms LibTwoSqP2.blt_false
#print axioms LibTwoSqP2.ble_true
#print axioms LibTwoSqP2.ble_false
#print axioms LibTwoSqP2.P_true
#print axioms LibTwoSqP2.dec
#print axioms LibTwoSqP2.P_mk
#print axioms LibTwoSqP2.enc_lt
#print axioms LibTwoSqP2.lt_of_sq
