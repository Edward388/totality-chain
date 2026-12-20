/-
  T330 piece 1961. found/Pnp1961 -- constant registers for the head of the checker (route (a)-2, concrete
  checker H10-m): BitsL u l pushes the bits of l to register u, last bit first, so that the register ends
  with l in front of what it held; HL ps does this for a list ps of (register, bits) pairs one after the
  other. hl_run: from any registers x the program runs through HL ps in hlen ps steps and ends with the
  registers applyR ps x. applyR_miss and applyR_hit read one register of applyR ps x.

  BitsL, bitsL_len, iruns_congr, upd_upd, upd_self, bits_run, HL, hlen, hl_len, applyR, hl_run,
  applyR_miss, applyR_hit.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1959

namespace Found.Pnp1961

set_option autoImplicit false

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp1921 (CodeAt)

/-- Push the bits of l to register u, last bit first. -/
def BitsL (u : Nat) : List Bool -> List IIns
  | [] => []
  | b :: l => BitsL u l ++ [.base (.push u b)]

theorem bitsL_len (u : Nat) : forall l, (BitsL u l).length = l.length
  | [] => rfl
  | b :: l => by
    show (BitsL u l ++ [IIns.base (.push u b)]).length = l.length + 1
    rw [Found.Pnp668.len_app, bitsL_len u l]
    rfl

theorem iruns_congr (xs : List (List Bool)) (q : List IIns) (n o o' : Nat) (x y y' : Nat -> List Bool)
    (h : IRuns xs q n o x o' y) (e : forall i, y i = y' i) : IRuns xs q n o x o' y' :=
  ⟨h.1, fun i => (h.2 i).trans (e i)⟩

theorem upd_self (x : Nat -> List Bool) (u : Nat) (i : Nat) : x i = upd x u (x u) i := by
  cases hb : Nat.beq i u with
  | true =>
    have e := Nat.eq_of_beq_eq_true hb
    rw [e, upd_same]
  | false => rw [upd_other x u i (x u) hb]

theorem bits_run (xs : List (List Bool)) (q : List IIns) (u : Nat) : forall (l : List Bool) (o : Nat)
    (x : Nat -> List Bool), CodeAt q o (BitsL u l) ->
    IRuns xs q l.length o x (o + l.length) (upd x u (l ++ x u))
  | [], o, x, _ => ⟨rfl, fun i => upd_self x u i⟩
  | b :: l, o, x, h => by
    have s := Found.Pnp1929.code_app q o _ _ h
    have r1 := bits_run xs q u l o x s.1
    rw [bitsL_len] at s
    have c := Found.Pnp1929.code_cons q (o + l.length) _ _ s.2
    have r2 := Found.Pnp801.irun1_push xs q (o + l.length) u b c.1 (upd x u (l ++ x u))
    have r3 := iruns_seq xs q l.length 1 o (o + l.length) (o + l.length + 1) _ _ _ r1 r2
    refine iruns_congr xs q _ o _ _ _ _ r3 (fun i => ?_)
    cases hb : Nat.beq i u with
    | true =>
      have e := Nat.eq_of_beq_eq_true hb
      rw [e, upd_same, upd_same, upd_same]
      rfl
    | false =>
      rw [upd_other _ u i _ hb, upd_other _ u i _ hb, upd_other _ u i _ hb]

/-- Several (register, bits) pairs one after the other. -/
def HL : List (Nat × List Bool) -> List IIns
  | [] => []
  | p :: ps => BitsL p.1 p.2 ++ HL ps

def hlen : List (Nat × List Bool) -> Nat
  | [] => 0
  | p :: ps => p.2.length + hlen ps

theorem hl_len : forall ps, (HL ps).length = hlen ps
  | [] => rfl
  | p :: ps => by
    show (BitsL p.1 p.2 ++ HL ps).length = p.2.length + hlen ps
    rw [Found.Pnp668.len_app, bitsL_len, hl_len ps]

/-- The registers after the pairs ps. -/
def applyR : List (Nat × List Bool) -> (Nat -> List Bool) -> Nat -> List Bool
  | [], x => x
  | p :: ps, x => applyR ps (upd x p.1 (p.2 ++ x p.1))

theorem hl_run (xs : List (List Bool)) (q : List IIns) : forall (ps : List (Nat × List Bool)) (o : Nat)
    (x : Nat -> List Bool), CodeAt q o (HL ps) -> IRuns xs q (hlen ps) o x (o + hlen ps) (applyR ps x)
  | [], o, x, _ => ⟨rfl, fun _ => rfl⟩
  | p :: ps, o, x, h => by
    have s := Found.Pnp1929.code_app q o _ _ h
    have r1 := bits_run xs q p.1 p.2 o x s.1
    rw [bitsL_len] at s
    have r2 := hl_run xs q ps (o + p.2.length) (upd x p.1 (p.2 ++ x p.1)) s.2
    have r3 := iruns_seq xs q _ _ o _ _ _ _ _ r1 r2
    rw [Nat.add_assoc] at r3
    exact r3

/-- A register named by no pair keeps its value. -/
theorem applyR_miss (i : Nat) : forall (ps : List (Nat × List Bool)) (x : Nat -> List Bool),
    (forall p, List.Mem p ps -> Nat.beq i p.1 = false) -> applyR ps x i = x i
  | [], _, _ => rfl
  | p :: ps, x, h => by
    show applyR ps (upd x p.1 (p.2 ++ x p.1)) i = x i
    rw [applyR_miss i ps _ (fun p' hp => h p' (List.Mem.tail p hp))]
    exact upd_other x p.1 i _ (h p (List.Mem.head ps))

/-- The register of the first pair, named by no later pair, ends with its bits. -/
theorem applyR_hit (r : Nat) (v : List Bool) (ps : List (Nat × List Bool)) (x : Nat -> List Bool)
    (h : forall p, List.Mem p ps -> Nat.beq r p.1 = false) : applyR ((r, v) :: ps) x r = v ++ x r := by
  show applyR ps (upd x r (v ++ x r)) r = v ++ x r
  rw [applyR_miss r ps _ h, upd_same]

end Found.Pnp1961

#print axioms Found.Pnp1961.BitsL
#print axioms Found.Pnp1961.bitsL_len
#print axioms Found.Pnp1961.iruns_congr
#print axioms Found.Pnp1961.upd_self
#print axioms Found.Pnp1961.bits_run
#print axioms Found.Pnp1961.HL
#print axioms Found.Pnp1961.hlen
#print axioms Found.Pnp1961.hl_len
#print axioms Found.Pnp1961.applyR
#print axioms Found.Pnp1961.hl_run
#print axioms Found.Pnp1961.applyR_miss
#print axioms Found.Pnp1961.applyR_hit
