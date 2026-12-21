/-
  lib/acc/AccMagCone.lean — T46 shared library, P vs NP cells 4 and 5' (work/PNP_MAG.md, last link lin_sat): the hand
  chain of 2026-12-20 (L3, conp_check, prg_lin, c_one, c = 1 at depth 2, conv_poly) as Lean statements. A measure
  g : Nat → Nat gives, for L = log s, the exponent that the SAT routine pays (log-size of the SYM∘AND circuit, degree, or
  seed length). In the linear regime L ≤ n / D the routine has room for savings when 10·(1 + g L) + 1 ≤ n
  (Williams' fast evaluation of a SYM∘AND of log-size a on n − k variables needs 10·(k + a) ≤ n − k; k = 1).
    Lin g                 c = 1: g L ≤ K·L for L ≥ 1
    LinRoom g D           room for savings at every L ≥ 1, n ≥ 22 with D·L ≤ n
    room_of_lin, lin_of_room, cone_iff     (∃ D, LinRoom g D) ↔ Lin g      — c_one is exactly the room condition
    depth2_c1             Lin id: at depth 2 (the SYM∘AND itself) c = 1
    lin_sat_of_conv       conv_poly (Lin conv) ⇒ room for the converted circuits    — lin_sat ⇐ conv_poly
    not_lin_of, not_lin_ge  L·L ≤ g L ⇒ ¬ Lin g (L3: degree (log s)^D, D ≥ 2, has no room)
    sym_of_deg, lin_of_deg_bdd, not_lin_mul   the degree route: sym ≤ deg·b gives Lin sym only when b is bounded;
                          with b unbounded (b = log(n+1) grows with n = D·L) the product L·b L is not Lin — the three
                          measures agree on c only up to this factor (correction to the hand chain)
    anyS, anyS_unsat, anyS_hit   prg_lin: running all seeds decides GAP-UNSAT on the promise (seed measure)
    ProofSys, conp_dec    conp_check: a proof system for UNSAT gives the nondeterministic decision
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Semi

namespace LibAccMagCone

theorem half_le (c X : Nat) (h : 2 * c ≤ 2 * X) : c ≤ X :=
  match Nat.lt_or_ge X c with
  | Or.inl hlt => absurd (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_two))
      (Nat.le_trans (Nat.mul_le_mul_left 2 hlt) h)) (Nat.lt_irrefl _)
  | Or.inr hge => hge

/-- c = 1 for the measure g. -/
def Lin (g : Nat → Nat) : Prop := ∃ K, ∀ L, 1 ≤ L → g L ≤ K * L

/-- room for savings in the linear regime D·L ≤ n. -/
def LinRoom (g : Nat → Nat) (D : Nat) : Prop :=
  ∀ L n, 1 ≤ L → D * L ≤ n → 22 ≤ n → 10 * (1 + g L) + 1 ≤ n

/-- **c = 1 gives room.** -/
theorem room_of_lin (g : Nat → Nat) (K : Nat) (hg : ∀ L, 1 ≤ L → g L ≤ K * L) : LinRoom g (20 * K) := by
  intro L n hL hD hn
  have e1 : 20 * (K * L) = 20 * K * L := by lib_nat
  have h1 : 20 * g L ≤ n := Nat.le_trans (Nat.le_trans (Nat.mul_le_mul_left 20 (hg L hL)) (Nat.le_of_eq e1)) hD
  have e2 : 2 * (10 * (1 + g L) + 1) = 20 * g L + 22 := by generalize g L = a; lib_nat
  exact half_le _ _ (Nat.le_trans (Nat.le_of_eq e2)
    (Nat.le_trans (Nat.add_le_add h1 hn) (Nat.le_of_eq (Nat.two_mul n).symm)))

/-- **Room forces c = 1.** -/
theorem lin_of_room (g : Nat → Nat) (D : Nat) (h : LinRoom g D) : Lin g :=
  ⟨D + 22, fun L hL => by
    have h1 := h L (D * L + 22) hL (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    have h2 : g L ≤ 10 * (1 + g L) + 1 :=
      Nat.le_trans (Nat.le_add_left (g L) 1)
        (Nat.le_trans (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ (Nat.le_add_left 1 9)))
          (Nat.le_add_right _ 1))
    have h3 : 22 ≤ 22 * L := Nat.le_trans (Nat.le_of_eq (Nat.mul_one 22).symm) (Nat.mul_le_mul_left 22 hL)
    have e : D * L + 22 * L = (D + 22) * L := by lib_nat
    exact Nat.le_trans h2 (Nat.le_trans h1 (Nat.le_trans (Nat.add_le_add_left h3 _) (Nat.le_of_eq e)))⟩

/-- **c_one is exactly the room condition.** -/
theorem cone_iff (g : Nat → Nat) : (∃ D, LinRoom g D) ↔ Lin g :=
  ⟨fun ⟨D, h⟩ => lin_of_room g D h, fun ⟨K, h⟩ => ⟨20 * K, room_of_lin g K h⟩⟩

/-- **Depth 2: c = 1.** -/
theorem depth2_c1 : Lin (fun L => L) := ⟨1, fun L _ => Nat.le_of_eq (Nat.one_mul L).symm⟩

/-- **lin_sat ⇐ conv_poly.** -/
theorem lin_sat_of_conv (conv : Nat → Nat) (h : Lin conv) : ∃ D, LinRoom conv D := (cone_iff conv).2 h

theorem not_lin_of (g : Nat → Nat) (h : ∀ K, ∃ L, 1 ≤ L ∧ K * L < g L) : ¬ Lin g :=
  fun ⟨K, hK⟩ => match h K with
  | ⟨L, hL, hlt⟩ => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlt (hK L hL))

/-- **L3: a quadratic measure has no room.** -/
theorem not_lin_ge (g : Nat → Nat) (hg : ∀ L, L * L ≤ g L) : ¬ Lin g :=
  not_lin_of g (fun K => ⟨K + 1, Nat.le_add_left 1 K,
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos K)) (Nat.le_of_eq (Nat.succ_mul K (K + 1)).symm))
      (hg (K + 1))⟩)

/-- the degree route: monomial count ≤ degree times b. -/
theorem sym_of_deg (deg sym b : Nat → Nat) (K : Nat) (hd : ∀ L, 1 ≤ L → deg L ≤ K * L)
    (hm : ∀ L, sym L ≤ deg L * b L) : ∀ L, 1 ≤ L → sym L ≤ K * L * b L :=
  fun L hL => Nat.le_trans (hm L) (Nat.mul_le_mul_right _ (hd L hL))

theorem lin_of_deg_bdd (deg sym b : Nat → Nat) (K B : Nat) (hd : ∀ L, 1 ≤ L → deg L ≤ K * L)
    (hm : ∀ L, sym L ≤ deg L * b L) (hb : ∀ L, b L ≤ B) : Lin sym :=
  ⟨K * B, fun L hL => by
    have e : K * L * B = K * B * L := by lib_nat
    exact Nat.le_trans (sym_of_deg deg sym b K hd hm L hL) (Nat.le_trans (Nat.mul_le_mul_left _ (hb L)) (Nat.le_of_eq e))⟩

/-- **The log factor is a real loss.** -/
theorem not_lin_mul (b : Nat → Nat) (hb : ∀ K, ∃ L, 1 ≤ L ∧ K < b L) : ¬ Lin (fun L => L * b L) :=
  not_lin_of _ (fun K => match hb K with
  | ⟨L, hL, hK⟩ => ⟨L, hL,
      Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hL) (Nat.le_of_eq (Nat.succ_mul K L).symm))
        (Nat.le_trans (Nat.mul_le_mul_right L hK) (Nat.le_of_eq (Nat.mul_comm _ _)))⟩)

/-- run all seeds. -/
def anyS (T : List Bool → Bool) : List (List Bool) → Bool
  | [] => false
  | s :: S => T s || anyS T S

theorem anyS_unsat (C : List Bool → Bool) (G : List Bool → List Bool) (hU : ∀ x, C x = false) :
    ∀ S, anyS (fun s => C (G s)) S = false
  | [] => rfl
  | s :: S => by show (C (G s) || anyS (fun s => C (G s)) S) = false; rw [hU, anyS_unsat C G hU S]; rfl

/-- **prg_lin: on the promise, the seeds decide GAP-UNSAT.** -/
theorem anyS_hit (T : List Bool → Bool) : ∀ S s, s ∈ S → T s = true → anyS T S = true
  | _ :: _, _, List.Mem.head _, h => by show (T _ || _) = true; rw [h]; rfl
  | a :: S, s, List.Mem.tail _ hm, h => by
    show (T a || anyS T S) = true; rw [anyS_hit T S s hm h]; exact Bool.or_true _

/-- a proof system for UNSAT with proofs of length ≤ ell. -/
def ProofSys (V : List Bool → List Bool → Bool) (ell : Nat) (Uns : List Bool → Prop) : Prop :=
  ∀ c, Uns c ↔ ∃ pi : List Bool, pi.length ≤ ell ∧ V c pi = true

/-- **conp_check: the proof system gives the nondeterministic decision.** -/
theorem conp_dec (V : List Bool → List Bool → Bool) (ell : Nat) (Uns : List Bool → Prop) (h : ProofSys V ell Uns)
    (c : List Bool) (pi : List Bool) (hl : pi.length ≤ ell) (hv : V c pi = true) : Uns c :=
  (h c).2 ⟨pi, hl, hv⟩

end LibAccMagCone

#print axioms LibAccMagCone.half_le
#print axioms LibAccMagCone.room_of_lin
#print axioms LibAccMagCone.lin_of_room
#print axioms LibAccMagCone.cone_iff
#print axioms LibAccMagCone.depth2_c1
#print axioms LibAccMagCone.lin_sat_of_conv
#print axioms LibAccMagCone.not_lin_of
#print axioms LibAccMagCone.not_lin_ge
#print axioms LibAccMagCone.sym_of_deg
#print axioms LibAccMagCone.lin_of_deg_bdd
#print axioms LibAccMagCone.not_lin_mul
#print axioms LibAccMagCone.anyS_unsat
#print axioms LibAccMagCone.anyS_hit
#print axioms LibAccMagCone.conp_dec
