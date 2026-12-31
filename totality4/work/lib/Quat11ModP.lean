/-
  lib/Quat11ModP.lean — T46 shared library (G2191, for agent1 T51/G4 Brandt matrices B(p)): the modulus-p tools
  for left ideals Λx + pΛ of Λ = ℤ[θ] ⊕ ℤ[θ]j (θ² = θ − 3, j² = −1), for any p ≥ 1 (written q + 1).
    sc, sc_coord, sc_central        the scalar p = ((p, 0), 0) and its action;  p z = z p
    nzM, nzM_mul, sepBM, sepM       t − v with a coordinate ≢ 0 (mod p) ⇒ t ≠ v + pU   (% bridged by mod_eq_md)
    digs, mem_digs, parM, boxP       a = a₀ + p a₁ with a₀ ∈ {0, …, p − 1}
    reduceM                          y x + p z = y₀ x + p U with y₀ ∈ boxP
    MemP, mem_transP                 w ∈ Λg + pΛ, and its transitivity
    princP                           c g = p ⇒ y g + p z = (y + z c) g      (principal: Λg + pΛ = Λg)
    noNormP                          a decided table ⇒ no element of norm p in Λg + pΛ  (via Quat11Enum.complete)
    not_memP                         a decided table ⇒ t ∉ Λx + pΛ
    anyL, rowOKP, classifyP          classification of the residues from a decided witness table (Row of Quat11Ideals2)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Quat11Ideals2
import lib.CDQuatTr
import lib.NatModBridge
import lib.LocalTern

namespace LibQuat11ModP
open DetChain LibCDQuat LibQuadT LibQuatIdeal LibQuat11Units LibQuat11Assoc LibQuat11Enum LibQuat11NonPrin
  LibQuat11Ideals2 LibCDQuatTr

variable (q : Nat)

/-- the scalar p = q + 1 -/
def sc : El := ((((q + 1 : Nat) : Int), (0 : Int)), ((0 : Int), (0 : Int)))

theorem sc_coord (U : El) : qm L11 cc (sc q) U
    = (((((q + 1 : Nat) : Int) * U.1.1 + -(3 * (0 * U.1.2))), (((q + 1 : Nat) : Int) * U.1.2 + 0 * U.1.1 + 1 * (0 * U.1.2))),
       ((((q + 1 : Nat) : Int) * U.2.1 + -(3 * (0 * U.2.2))), (((q + 1 : Nat) : Int) * U.2.2 + 0 * U.2.1 + 1 * (0 * U.2.2)))) := by
  rw [show sc q = ((((q + 1 : Nat) : Int), (0 : Int)), O11.zero) from rfl, sc_l]; rfl

theorem sc_fixed : L11.sg (((q + 1 : Nat) : Int), (0 : Int)) = (((q + 1 : Nat) : Int), (0 : Int)) :=
  LibQuad.pext (by show ((q + 1 : Nat) : Int) + 1 * 0 = ((q + 1 : Nat) : Int); lib_int) (by show -(0 : Int) = 0; rfl)

theorem sc_central (z : El) : qm L11 cc z (sc q) = qm L11 cc (sc q) z := by
  rw [show sc q = ((((q + 1 : Nat) : Int), (0 : Int)), O11.zero) from rfl, qm_sc_r L11 cc (sc_fixed q), qm_sc_l]

theorem sc_left (y z : El) : qm L11 cc y (qm L11 cc (sc q) z) = qm L11 cc (sc q) (qm L11 cc y z) := by
  rw [← qm_assoc L11 cc rfl, sc_central, qm_assoc L11 cc rfl]

/-! ## separation mod p -/

def nzM (k : Int) : Bool := !(Nat.beq (k.natAbs % (q + 1)) 0)

theorem negOfNat_abs : ∀ k : Nat, (Int.negOfNat k).natAbs = k
  | 0 => rfl
  | _ + 1 => rfl

theorem abs_mul_nat (m : Nat) : ∀ u : Int, ((m : Int) * u).natAbs = m * u.natAbs
  | .ofNat _ => rfl
  | .negSucc n => negOfNat_abs (m * (n + 1))

theorem nzM_mul (u : Int) : nzM q (((q + 1 : Nat) : Int) * u) = false := by
  show (!(Nat.beq ((((q + 1 : Nat) : Int) * u).natAbs % (q + 1)) 0)) = false
  rw [abs_mul_nat, LibNatMod.mod_eq_md (Nat.succ_pos q), LibMod.md_zero_of_dvd (Nat.succ_pos q) ⟨u.natAbs, rfl⟩]
  rfl

def sepBM (v t : El) : Bool :=
  nzM q (t.1.1 - v.1.1) || nzM q (t.1.2 - v.1.2) || nzM q (t.2.1 - v.2.1) || nzM q (t.2.2 - v.2.2)

theorem sepM {v t : El} (hs : sepBM q v t = true) (U : El) : padd L11 v (qm L11 cc (sc q) U) ≠ t := by
  intro h
  rw [sc_coord] at h
  have h1 : t.1.1 - v.1.1 = ((q + 1 : Nat) : Int) * U.1.1 := by
    rw [← h]; show v.1.1 + (((q + 1 : Nat) : Int) * U.1.1 + -(3 * (0 * U.1.2))) - v.1.1 = _; lib_int
  have h2 : t.1.2 - v.1.2 = ((q + 1 : Nat) : Int) * U.1.2 := by
    rw [← h]; show v.1.2 + (((q + 1 : Nat) : Int) * U.1.2 + 0 * U.1.1 + 1 * (0 * U.1.2)) - v.1.2 = _; lib_int
  have h3 : t.2.1 - v.2.1 = ((q + 1 : Nat) : Int) * U.2.1 := by
    rw [← h]; show v.2.1 + (((q + 1 : Nat) : Int) * U.2.1 + -(3 * (0 * U.2.2))) - v.2.1 = _; lib_int
  have h4 : t.2.2 - v.2.2 = ((q + 1 : Nat) : Int) * U.2.2 := by
    rw [← h]; show v.2.2 + (((q + 1 : Nat) : Int) * U.2.2 + 0 * U.2.1 + 1 * (0 * U.2.2)) - v.2.2 = _; lib_int
  have : sepBM q v t = false := by
    unfold sepBM; rw [h1, h2, h3, h4, nzM_mul, nzM_mul, nzM_mul, nzM_mul]; rfl
  rw [this] at hs; exact Bool.noConfusion hs

/-! ## reduction mod p -/

def digs : Nat → List Int
  | 0 => []
  | k + 1 => (k : Int) :: digs k

theorem mem_digs : ∀ {k ρ : Nat}, ρ < k → (ρ : Int) ∈ digs k
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, ρ, h => by
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
    | inl e => rw [e]; exact List.Mem.head _
    | inr l => exact List.Mem.tail _ (mem_digs l)

theorem parM (a : Int) : ∃ a0 a1 : Int, a0 ∈ digs (q + 1) ∧ a = a0 + ((q + 1 : Nat) : Int) * a1 := by
  obtain ⟨k, ρ, hρ, hk⟩ := LibLocalTern.int_rem (m := q + 1) (Nat.succ_pos q) a
  exact ⟨(ρ : Int), k, mem_digs hρ, by rw [hk]; lib_int⟩

def boxP : List El := pairs (pairs (digs (q + 1)) (digs (q + 1))) (pairs (digs (q + 1)) (digs (q + 1)))

theorem split_yM (y : El) : ∃ y0 y1 : El, y0 ∈ boxP q ∧ y = padd L11 y0 (qm L11 cc (sc q) y1) := by
  obtain ⟨⟨a, b⟩, ⟨d, e⟩⟩ := y
  obtain ⟨a0, a1, ha, ea⟩ := parM q a
  obtain ⟨b0, b1, hb, eb⟩ := parM q b
  obtain ⟨d0, d1, hd, ed⟩ := parM q d
  obtain ⟨e0, e1, he, ee⟩ := parM q e
  refine ⟨((a0, b0), (d0, e0)), ((a1, b1), (d1, e1)), mem_pairs _ (mem_pairs _ ha hb) (mem_pairs _ hd he), ?_⟩
  rw [sc_coord]
  show ((a, b), (d, e)) = ((a0 + (((q + 1 : Nat) : Int) * a1 + -(3 * (0 * b1))), b0 + (((q + 1 : Nat) : Int) * b1 + 0 * a1 + 1 * (0 * b1))),
    (d0 + (((q + 1 : Nat) : Int) * d1 + -(3 * (0 * e1))), e0 + (((q + 1 : Nat) : Int) * e1 + 0 * d1 + 1 * (0 * e1))))
  rw [ea, eb, ed, ee]
  exact pair_eq (pair_eq (by lib_int) (by lib_int)) (pair_eq (by lib_int) (by lib_int))

theorem reduceM (x y z : El) : ∃ y0 U : El, y0 ∈ boxP q ∧
    padd L11 (qm L11 cc y x) (qm L11 cc (sc q) z) = padd L11 (qm L11 cc y0 x) (qm L11 cc (sc q) U) := by
  obtain ⟨y0, y1, h0, hy⟩ := split_yM q y
  refine ⟨y0, padd L11 (qm L11 cc y1 x) z, h0, ?_⟩
  rw [hy, qm_add_l, qm_assoc L11 cc rfl (sc q) y1 x, padd_assoc, qm_add_r]

/-! ## ideals -/

def MemP (g w : El) : Prop := ∃ y z : El, w = padd L11 (qm L11 cc y g) (qm L11 cc (sc q) z)

theorem mem_transP {g x w : El} (h1 : MemP q g x) (h2 : MemP q x w) : MemP q g w := by
  obtain ⟨y', z', hx⟩ := h1
  obtain ⟨y, z, hw⟩ := h2
  refine ⟨qm L11 cc y y', padd L11 (qm L11 cc y z') z, ?_⟩
  rw [hw, hx, qm_add_r, sc_left, ← qm_assoc L11 cc rfl, padd_assoc, qm_add_r L11 cc (sc q)]

/-- **c g = p ⇒ Λg + pΛ = Λg.** -/
theorem princP {c g : El} (hc : qm L11 cc c g = sc q) (y z : El) :
    padd L11 (qm L11 cc y g) (qm L11 cc (sc q) z) = qm L11 cc (padd L11 y (qm L11 cc z c)) g := by
  rw [qm_add_l, qm_assoc L11 cc rfl, hc, sc_central]

def chkTP (x t : El) : Bool := allL (fun y0 => sepBM q (qm L11 cc y0 x) t) (boxP q)

theorem not_memP {x t : El} (hc : chkTP q x t = true) : ¬ MemP q x t := by
  intro ⟨y, z, h⟩
  obtain ⟨y0, U, h0, e⟩ := reduceM q x y z
  rw [e] at h
  exact sepM q (allL_spec (fun y0 => sepBM q (qm L11 cc y0 x) t) hc h0) U h.symm

def noNormB (g : El) (K : Nat) : Bool :=
  allL (fun y0 => allL (fun t => sepBM q (qm L11 cc y0 g) t) (normL (Int.ofNat (q + 1)) K)) (boxP q)

/-- **A decided table ⇒ no element of norm p in Λg + pΛ.** -/
theorem noNormP {g : El} {K : Nat} (hc : noNormB q g K = true) (hK : 12 * (q + 1) < 11 * ((K + 1) * (K + 1)))
    (y z : El) {a b d e : Int} (h : en a b + en d e = Int.ofNat (q + 1)) :
    padd L11 (qm L11 cc y g) (qm L11 cc (sc q) z) ≠ ((a, b), (d, e)) := by
  obtain ⟨y0, U, h0, ee⟩ := reduceM q g y z
  rw [ee]
  exact sepM q (allL_spec (fun t => sepBM q (qm L11 cc y0 g) t)
    (allL_spec (fun y0 => allL (fun t => sepBM q (qm L11 cc y0 g) t) (normL (Int.ofNat (q + 1)) K)) hc h0)
    (complete h hK)) U

/-! ## classification from a witness table -/

def anyL {X : Type} (p : X → Bool) : List X → Bool
  | [] => false
  | x :: l => p x || anyL p l

theorem anyL_spec {X : Type} (p : X → Bool) : ∀ {l : List X}, anyL p l = true → ∃ h, h ∈ l ∧ p h = true
  | [], hh => Bool.noConfusion hh
  | y :: l, hh => by
    cases hy : p y with
    | true => exact ⟨y, List.Mem.head _, hy⟩
    | false =>
      have h' : anyL p l = true := by
        have e : anyL p (y :: l) = anyL p l := by show (p y || anyL p l) = _; rw [hy]; rfl
        rw [← e]; exact hh
      obtain ⟨h, hm, hp⟩ := anyL_spec p h'
      exact ⟨h, List.Mem.tail _ hm, hp⟩

def rowOKP (gens : List El) (r : Row) : Bool :=
  decide (r.x = padd L11 (qm L11 cc r.y r.g) (qm L11 cc (sc q) r.z)) &&
  decide (r.g = padd L11 (qm L11 cc r.y' r.x) (qm L11 cc (sc q) r.z')) && anyL (fun h => decide (h = r.g)) gens

def dPB (x : El) : Bool := Nat.beq ((en x.1.1 x.1.2 + en x.2.1 x.2.2).natAbs % (q + 1)) 0

/-- **Classification: a decided witness table sends every nonzero residue with p ∣ N to a listed generator.** -/
theorem classifyP {gens : List El} {tb : List Row} (hok : allL (rowOKP q gens) tb = true)
    (hl : flt (fun x => dPB q x && nzB x) (boxP q) = xs tb) {x0 : El} (hx : x0 ∈ boxP q) (hd : dPB q x0 = true)
    (hz : nzB x0 = true) :
    ∃ g, g ∈ gens ∧ ∀ w, (MemP q x0 w → MemP q g w) ∧ (MemP q g w → MemP q x0 w) := by
  have hm : x0 ∈ xs tb := by
    rw [← hl]; exact mem_flt _ hx (by show (dPB q x0 && nzB x0) = true; rw [hd, hz]; rfl)
  obtain ⟨r, hr, ex⟩ := mem_xs hm
  obtain ⟨h1, h2, h3⟩ := and3 (allL_spec (rowOKP q gens) hok hr)
  obtain ⟨g', hg', eg⟩ := anyL_spec _ h3
  have eg' : g' = r.g := of_decide_eq_true eg
  have m1 : MemP q r.g x0 := ⟨r.y, r.z, by rw [← ex]; exact of_decide_eq_true h1⟩
  have m2 : MemP q x0 r.g := ⟨r.y', r.z', by rw [← ex]; exact of_decide_eq_true h2⟩
  refine ⟨r.g, ?_, fun w => ⟨fun h => mem_transP q m1 h, fun h => mem_transP q m2 h⟩⟩
  rw [← eg']; exact hg'

end LibQuat11ModP

#print axioms LibQuat11ModP.sc_central
#print axioms LibQuat11ModP.nzM_mul
#print axioms LibQuat11ModP.sepM
#print axioms LibQuat11ModP.reduceM
#print axioms LibQuat11ModP.mem_transP
#print axioms LibQuat11ModP.princP
#print axioms LibQuat11ModP.not_memP
#print axioms LibQuat11ModP.noNormP
#print axioms LibQuat11ModP.classifyP

#print axioms LibQuat11ModP.sc_coord
#print axioms LibQuat11ModP.sc_fixed
#print axioms LibQuat11ModP.sc_left
#print axioms LibQuat11ModP.negOfNat_abs
#print axioms LibQuat11ModP.abs_mul_nat
#print axioms LibQuat11ModP.mem_digs
#print axioms LibQuat11ModP.parM
#print axioms LibQuat11ModP.split_yM
#print axioms LibQuat11ModP.anyL_spec
