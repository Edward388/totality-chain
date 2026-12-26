/-
  lib/acc/AccBlockPeel.lean — T46 shared library, P vs NP cell 5' (round 1105, step (3) of the block_unique plan,
  PNP_MAG 1102). Iterated block differences D along a list of blocks (D_congr, D_const: a constant function has zero
  differences) turn the XOR circuit into the circuit of the gates whose sets contain all those blocks, with it d phi
  (D_circ, tI_in, tI_out); with one such gate only, the circuit is that gate (xsN_single). Peeling: if the circuit is
  constant and a nonempty block list lies in the set of gate g0 and in no other gate's set, g0 is constant (peel, by
  it_nz from AccDelta3.no_two_zero).
    z3, ev_z, D, D_congr, D_constv, D_const, tI, AllLt, xsN_congr, D_circ, allU, tI_out, tI_in, xsN_zero,
    xsN_single, sU_zero, it_nz, peel
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccCircDiff
namespace LibAccBlockPeel
set_option autoImplicit false
open LibAccDelta3 (T3 nc dl it it_succ no_two_zero)
open LibAccSubXor (ev ev_dl)
open LibAccBlockDiff (sU bump gate_diff_out gate_diff_in beq_self sU_bump_in)
open LibAccCircDiff (xsN circ circD circ_diff)

def z3 : T3 := ⟨false, false, false⟩

theorem ev_z : ∀ c, ev z3 c = false
  | 0 => rfl
  | c + 1 => ev_z c

theorem xor_self' (p : Bool) : xor p p = false := by cases p <;> rfl

/-- iterated block differences along a list of blocks. -/
def D : List Nat → ((Nat → Nat) → Bool) → (Nat → Nat) → Bool
  | [], F, a => F a
  | b :: bs, F, a => xor (D bs F (bump a b)) (D bs F a)

theorem D_congr (F G : (Nat → Nat) → Bool) (h : ∀ a, F a = G a) : ∀ bs a, D bs F a = D bs G a
  | [], a => h a
  | b :: bs, a => by
    show xor (D bs F (bump a b)) (D bs F a) = xor (D bs G (bump a b)) (D bs G a)
    rw [D_congr F G h bs (bump a b), D_congr F G h bs a]

theorem D_constv (k : Bool) : ∀ bs (a a' : Nat → Nat), D bs (fun _ => k) a = D bs (fun _ => k) a'
  | [], _, _ => rfl
  | b :: bs, a, a' => by
    show xor (D bs (fun _ => k) (bump a b)) (D bs (fun _ => k) a) = xor (D bs (fun _ => k) (bump a' b)) (D bs (fun _ => k) a')
    rw [D_constv k bs (bump a b) a, D_constv k bs (bump a' b) a', xor_self', xor_self']

theorem D_const (k : Bool) (b : Nat) (bs : List Nat) (a : Nat → Nat) : D (b :: bs) (fun _ => k) a = false := by
  show xor (D bs (fun _ => k) (bump a b)) (D bs (fun _ => k) a) = false
  rw [D_constv k bs (bump a b) a, xor_self']

/-- the gate functions after the differences along bs. -/
def tI (U : Nat → Nat → Bool) (t : Nat → T3) : List Nat → Nat → T3
  | [], g => t g
  | b :: bs, g => cond (U g b) (dl (tI U t bs g)) z3

def AllLt : List Nat → Nat → Prop
  | [], _ => True
  | b :: bs, K => b < K ∧ AllLt bs K

theorem xsN_congr (F G : Nat → (Nat → Nat) → Bool) (a : Nat → Nat) (h : ∀ g, F g a = G g a) :
    ∀ r, xsN F r a = xsN G r a
  | 0 => rfl
  | r + 1 => by
    show xor (xsN F r a) (F r a) = xor (xsN G r a) (G r a)
    rw [xsN_congr F G a h r, h r]

/-- **Iterated differences of the circuit.** -/
theorem D_circ (U : Nat → Nat → Bool) (t : Nat → T3) (K r : Nat) :
    ∀ bs, AllLt bs K → ∀ a, D bs (xsN (circ U t K) r) a = xsN (circ U (tI U t bs) K) r a
  | [], _, _ => rfl
  | b :: bs, ⟨hb, hbs⟩, a => by
    show xor (D bs (xsN (circ U t K) r) (bump a b)) (D bs (xsN (circ U t K) r) a) = _
    rw [D_circ U t K r bs hbs (bump a b), D_circ U t K r bs hbs a, circ_diff U (tI U t bs) K b hb a r]
    refine xsN_congr _ _ a (fun g => ?_) r
    show cond (U g b) (ev (dl (tI U t bs g)) (sU (U g) a K)) false = ev (cond (U g b) (dl (tI U t bs g)) z3) (sU (U g) a K)
    cases U g b with
    | true => rfl
    | false => exact (ev_z _).symm

/-- all blocks of bs are in the gate's set. -/
def allU (P : Nat → Bool) : List Nat → Bool
  | [] => true
  | b :: bs => P b && allU P bs

theorem dl_z : dl z3 = z3 := rfl

theorem tI_out (U : Nat → Nat → Bool) (t : Nat → T3) (g : Nat) : ∀ bs, allU (U g) bs = false → tI U t bs g = z3
  | [], h => Bool.noConfusion h
  | b :: bs, h => by
    show cond (U g b) (dl (tI U t bs g)) z3 = z3
    cases e : U g b with
    | false => rfl
    | true =>
      have h' : allU (U g) bs = false := by
        have : (true && allU (U g) bs) = false := by rw [← e]; exact h
        exact this
      show dl (tI U t bs g) = z3
      rw [tI_out U t g bs h']; rfl

theorem tI_in (U : Nat → Nat → Bool) (t : Nat → T3) (g : Nat) : ∀ bs, allU (U g) bs = true → tI U t bs g = it bs.length (t g)
  | [], _ => rfl
  | b :: bs, h => by
    have hb : U g b = true := by
      revert h; show (U g b && allU (U g) bs) = true → U g b = true
      cases U g b <;> intro h <;> first | rfl | exact Bool.noConfusion h
    have h' : allU (U g) bs = true := by
      revert h; show (U g b && allU (U g) bs) = true → allU (U g) bs = true
      rw [hb]; exact id
    show cond (U g b) (dl (tI U t bs g)) z3 = it (bs.length + 1) (t g)
    rw [hb, it_succ, tI_in U t g bs h']; rfl

theorem xsN_zero (U : Nat → Nat → Bool) (t : Nat → T3) (K : Nat) (a : Nat → Nat) :
    ∀ r, (∀ g, g < r → t g = z3) → xsN (circ U t K) r a = false
  | 0, _ => rfl
  | r + 1, h => by
    show xor (xsN (circ U t K) r a) (ev (t r) (sU (U r) a K)) = false
    rw [xsN_zero U t K a r (fun g hg => h g (Nat.lt_succ_of_lt hg)), h r (Nat.lt_succ_self r), ev_z]; rfl

theorem xsN_single (U : Nat → Nat → Bool) (t : Nat → T3) (K g0 : Nat) (a : Nat → Nat) :
    ∀ r, g0 < r → (∀ g, g < r → g ≠ g0 → t g = z3) → xsN (circ U t K) r a = ev (t g0) (sU (U g0) a K)
  | 0, h0, _ => absurd h0 (Nat.not_lt_zero g0)
  | r + 1, h0, h => by
    show xor (xsN (circ U t K) r a) (ev (t r) (sU (U r) a K)) = _
    cases Nat.lt_or_ge g0 r with
    | inl hl =>
      have hne : r ≠ g0 := fun e => absurd (e ▸ hl) (Nat.lt_irrefl g0)
      rw [xsN_single U t K g0 a r hl (fun g hg hn => h g (Nat.lt_succ_of_lt hg) hn), h r (Nat.lt_succ_self r) hne, ev_z]
      cases ev (t g0) (sU (U g0) a K) <;> rfl
    | inr hg =>
      have e : g0 = r := Nat.le_antisymm (Nat.le_of_lt_succ h0) hg
      subst e
      rw [xsN_zero U t K a g0 (fun g hg' => h g (Nat.lt_succ_of_lt hg') (fun e => absurd (e ▸ hg') (Nat.lt_irrefl g)))]
      cases ev (t g0) (sU (U g0) a K) <;> rfl

theorem sU_zero (U : Nat → Bool) : ∀ K, sU U (fun _ => 0) K = 0
  | 0 => rfl
  | K + 1 => by
    show sU U (fun _ => 0) K + cond (U K) 0 0 = 0
    rw [sU_zero U K]; cases U K <;> rfl

theorem it_nz (t : T3) (h : nc t = true) (d : Nat) : (it (d + 1) t).a = true ∨ (it (d + 1) t).b = true := by
  have h2 := no_two_zero t h d
  rw [show d + 2 = (d + 1) + 1 from rfl, it_succ (d + 1)] at h2
  revert h2
  generalize it (d + 1) t = s
  cases s with
  | mk a b c => cases a <;> cases b <;> intro h2 <;> first | exact Or.inl rfl | exact Or.inr rfl | (cases h2 with | inl h => exact Bool.noConfusion h | inr h => exact Bool.noConfusion h)

/-- **Peeling a maximal gate.** If an XOR circuit of MOD_3 gates on block unions is constant, bs (nonempty, blocks
    below K) lies in the set of gate g0 and in no other gate's set, then g0 is a constant gate. -/
theorem peel (U : Nat → Nat → Bool) (t : Nat → T3) (K r : Nat) (k : Bool) (g0 b0 : Nat) (bs : List Nat)
    (hk : ∀ a, xsN (circ U t K) r a = k) (hlt : AllLt (b0 :: bs) K) (hin : allU (U g0) (b0 :: bs) = true)
    (hout : ∀ g, g < r → g ≠ g0 → allU (U g) (b0 :: bs) = false) (hg0 : g0 < r) : nc (t g0) = false := by
  have key : ∀ a, ev (it (bs.length + 1) (t g0)) (sU (U g0) a K) = false := fun a => by
    have e1 := D_circ U t K r (b0 :: bs) hlt a
    have e2 : D (b0 :: bs) (xsN (circ U t K) r) a = false :=
      (D_congr _ _ hk (b0 :: bs) a).trans (D_const k b0 bs a)
    rw [e2, xsN_single U (tI U t (b0 :: bs)) K g0 a r hg0 (fun g hg hn => tI_out U t g _ (hout g hg hn)),
      tI_in U t g0 _ hin] at e1
    exact e1.symm
  have hb0 : U g0 b0 = true := by
    revert hin; show (U g0 b0 && allU (U g0) bs) = true → U g0 b0 = true
    cases U g0 b0 <;> intro h <;> first | rfl | exact Bool.noConfusion h
  have k0 := key (fun _ => 0)
  rw [sU_zero] at k0
  have k1 := key (bump (fun _ => 0) b0)
  rw [sU_bump_in (U g0) (fun _ => 0) b0 hb0 K hlt.1, sU_zero] at k1
  cases hnc : nc (t g0) with
  | false => rfl
  | true =>
    cases it_nz (t g0) hnc bs.length with
    | inl h => exact absurd (h.symm.trans k0) (fun e => Bool.noConfusion e)
    | inr h => exact absurd (h.symm.trans k1) (fun e => Bool.noConfusion e)

end LibAccBlockPeel

#print axioms LibAccBlockPeel.ev_z
#print axioms LibAccBlockPeel.xor_self'
#print axioms LibAccBlockPeel.D_congr
#print axioms LibAccBlockPeel.D_constv
#print axioms LibAccBlockPeel.D_const
#print axioms LibAccBlockPeel.xsN_congr
#print axioms LibAccBlockPeel.D_circ
#print axioms LibAccBlockPeel.dl_z
#print axioms LibAccBlockPeel.tI_out
#print axioms LibAccBlockPeel.tI_in
#print axioms LibAccBlockPeel.xsN_zero
#print axioms LibAccBlockPeel.xsN_single
#print axioms LibAccBlockPeel.sU_zero
#print axioms LibAccBlockPeel.it_nz
#print axioms LibAccBlockPeel.peel
