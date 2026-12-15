/-
  T330 piece 1534. found/Pnp1534 -- counting the entries of a register in binary (route (a)-2, PNP_MAP
  note 91 progress 166, step (c2-c)): the skeleton entry check compares binary positions with lengths,
  so a length has to be turned into a binary number. CntUAt q o u p v t E is two instructions and an
  adder: pop u (to E when empty), push one bit on v, add v to p with the adder AddAtB of Pnp1302
  (temporary t) and go back. cnt_run: from l in u, a binary a in p and v, t empty, the run ends at E
  with u, v, t empty and a binary number b in p with binV b = binV a + |l|, every other register as
  at the start.

  CntUAt; inc_val, cnt_run.
    * CntUAt; cnt_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1302
import found.Pnp801

namespace Found.Pnp1534

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns inthI binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp70 (bsel)
open Found.Pnp801 (irun1_pop_nil irun1_pop_cons irun1_push)
open Found.Pnp1302 (addL AddAtB add_run binV_addL)

/-- The counting gadget. -/
structure CntUAt (q : List IIns) (o u p v t E : Nat) : Prop where
  i0 : inthI q o = some (.base (.pop u E (o + 1) (o + 1)))
  i1 : inthI q (o + 1) = some (.base (.push v true))
  ad : AddAtB q (o + 2) p v t o

/-- Adding the one-bit number. -/
theorem inc_val (a : List Bool) : binV (addL false a (true :: [])) = binV a + 1 := by
  rw [binV_addL]; rfl

theorem bsel_same (c : Bool) (w : Nat) : bsel c w w = w := by
  cases c with
  | true => rfl
  | false => rfl

/-- The counting run. -/
theorem cnt_run (xs : List (List Bool)) (q : List IIns) (o u p v t E : Nat) (he : CntUAt q o u p v t E)
    (hpv : Nat.beq p v = false) (hvp : Nat.beq v p = false) (hpt : Nat.beq p t = false) (htp : Nat.beq t p = false)
    (hvt : Nat.beq v t = false) (htv : Nat.beq t v = false) (hup : Nat.beq u p = false) (hpu : Nat.beq p u = false)
    (huv : Nat.beq u v = false) (hvu : Nat.beq v u = false) (hut : Nat.beq u t = false) (htu : Nat.beq t u = false) :
    forall (l a : List Bool) (x : Nat -> List Bool), x u = l -> x p = a -> x v = [] -> x t = [] ->
      Exists fun N => Exists fun y => Exists fun bb =>
        IRuns xs q N o x E y /\ y p = bb /\ binV bb = binV a + l.length /\ y u = [] /\ y v = [] /\ y t = [] /\
        forall r, Nat.beq r u = false -> Nat.beq r p = false -> Nat.beq r v = false -> Nat.beq r t = false ->
          y r = x r
  | [], a, x, xu, xp, xv, xt =>
    ⟨1, x, a, irun1_pop_nil xs q o u E (o + 1) (o + 1) he.i0 x xu, xp, rfl, xu, xv, xt, fun _ _ _ _ _ => rfl⟩
  | c :: l, a, x, xu, xp, xv, xt => by
    have R0 := irun1_pop_cons xs q o u E (o + 1) (o + 1) he.i0 x c l xu
    rw [bsel_same] at R0
    have R1 := irun1_push xs q (o + 1) v true he.i1 (upd x u l)
    have x1v : upd (upd x u l) v (true :: upd x u l v) v = true :: [] := by
      rw [upd_same, upd_other x u v l hvu, xv]
    have x1p : upd (upd x u l) v (true :: upd x u l v) p = a := by
      rw [upd_other _ v p _ hpv, upd_other x u p l hpu, xp]
    have x1t : upd (upd x u l) v (true :: upd x u l v) t = [] := by
      rw [upd_other _ v t _ htv, upd_other x u t l htu, xt]
    obtain ⟨N2, y2, _, R2, p2, v2, t2, k2⟩ := add_run xs q (o + 2) p v t o he.ad hpv hvp hpt htp hvt htv a (true :: [])
      _ x1p x1v x1t
    have u2 : y2 u = l := by
      rw [k2 u hup huv hut, upd_other _ v u _ huv, upd_same]
    obtain ⟨N3, y3, b3, R3, p3, b3v, u3, v3, t3, k3⟩ := cnt_run xs q o u p v t E he hpv hvp hpt htp hvt htv hup hpu huv hvu
      hut htu l (addL false a (true :: [])) y2 u2 p2 v2 t2
    refine ⟨_, y3, b3, iruns_seq xs q _ N3 _ _ _ _ _ _ (iruns_seq xs q _ N2 _ _ _ _ _ _ (iruns_seq xs q 1 1 _ _ _ _ _ _ R0 R1) R2) R3,
      p3, ?_, u3, v3, t3, fun r ru rp rv rt => ?_⟩
    · rw [b3v, inc_val, Nat.add_assoc, Nat.add_comm 1 l.length]; rfl
    · rw [k3 r ru rp rv rt, k2 r rp rv rt, upd_other _ v r _ rv, upd_other x u r l ru]

end Found.Pnp1534

#print axioms Found.Pnp1534.inc_val
#print axioms Found.Pnp1534.bsel_same
#print axioms Found.Pnp1534.cnt_run
