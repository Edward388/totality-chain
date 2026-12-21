/-
  lib/acc/AccL5Core.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification: the definitions of window 5's
  L′ body (Pnp2180–2200, 2026-12-20 01:09 PST list) in one standalone module with no imports, so that both trees can
  use the same definitions. getI, lkI, evI, cfI, cfIL (Pnp2186), md, dv, bitN, binT (Pnp2187), dotB (Pnp2188), walk
  (Pnp2189), eqb, eqbB, bitAt, agrH (Pnp2192), agreeB (Pnp2193), bv, valM (Pnp2195), anyS (Pnp2180), rvO (Pnp2184),
  mapC, allBits (Pnp8), vG5, bitG5, chkB5 (Pnp2200 as announced) and body5 (the L′ body). Sanity: len_binT,
  len_rvO_nil.
    len_binT, len_rvO, len_rvO_nil
  Lean 4 core only, proofs by hand, no axioms.
-/

namespace LibAccL5Core

def getI {T : Type} (z : T) : List T → Nat → T
  | [], _ => z
  | a :: l, i => match i with
    | 0 => a
    | i + 1 => getI z l i

def lkI (T : List (List Nat)) (a b : Nat) : Nat := getI 0 (getI [] T a) b

def evI (ta tm : List (List Nat)) (i0 x : Nat) : List Nat → Nat
  | [] => i0
  | c :: p => lkI ta c (lkI tm x (evI ta tm i0 x p))

def cfI (i0 i1 : Nat) (b : Bool) : Nat := match b with
  | true => i1
  | false => i0

def cfIL (i0 i1 : Nat) : List Bool → List Nat
  | [] => []
  | b :: z => cfI i0 i1 b :: cfIL i0 i1 z

def md (n : Nat) : Nat → Nat
  | 0 => 0
  | a + 1 => cond (Nat.beq (md n a + 1) n) 0 (md n a + 1)

def dv (n : Nat) : Nat → Nat
  | 0 => 0
  | a + 1 => cond (Nat.beq (md n a + 1) n) (dv n a + 1) (dv n a)

def bitN : Nat → Bool
  | 0 => false
  | _ + 1 => true

def binT : Nat → Nat → List Bool
  | 0, _ => []
  | t + 1, v => bitN (md 2 v) :: binT t (dv 2 v)

def dotB : List Bool → List Bool → Bool
  | [], _ => false
  | _ :: _, [] => false
  | a :: as, b :: ys => xor (a && b) (dotB as ys)

def walk (B : Nat) (v : Nat → Nat → Bool) : Nat → Nat → Nat → Bool
  | _, 0, _ => false
  | s, c + 1, i => match Nat.decLt i B with
    | isTrue _ => v s i
    | isFalse _ => walk B v (s + 1) c (i - B)

def eqb (a b : Bool) : Nat := match a, b with
  | false, false => 1
  | false, true => 0
  | true, false => 0
  | true, true => 1

def eqbB (x y : Bool) : Bool := match x, y with
  | false, false => true
  | false, true => false
  | true, false => false
  | true, true => true

def bitAt : List Bool → Nat → Bool
  | [], _ => false
  | x :: _, 0 => x
  | _ :: xs, k + 1 => bitAt xs k

def agrH (f g : Nat → Bool) : Nat → Nat → Nat
  | _, 0 => 0
  | s, N + 1 => eqb (f s) (g s) + agrH f g (s + 1) N

def agreeB : List Nat → List Bool → List Bool → Bool
  | [], _, _ => true
  | _ :: _, [], _ => false
  | i :: A, b :: bs, z => eqbB b (bitAt z i) && agreeB A bs z

def bv (b : Bool) : Nat := match b with
  | true => 1
  | false => 0

def valM : List Bool → Nat
  | [] => 0
  | b :: l => bv b * 2 ^ l.length + valM l

def anyS (c : List Bool → Bool) : List (List Bool) → Bool
  | [] => false
  | w :: ws => c w || anyS c ws

def rvO : List Bool → List Bool → List Bool
  | [], a => a
  | c :: r, a => rvO r (c :: a)

def mapC (b : Bool) : List (List Bool) → List (List Bool)
  | [] => []
  | p :: ps => (b :: p) :: mapC b ps

def allBits : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => mapC false (allBits n) ++ mapC true (allBits n)

def vG5 (t : Nat) (ta tm : List (List Nat)) (i0 i1 : Nat) (z : List Bool) (r j : Nat) : Bool :=
  dotB (rvO (binT (t + 1) j) []) (binT (t + 1) (evI ta tm i0 r (cfIL i0 i1 z)))

def bitG5 (t N B : Nat) (ta tm : List (List Nat)) (i0 i1 : Nat) (z : List Bool) (i : Nat) : Bool :=
  walk B (vG5 t ta tm i0 i1 z) 0 N i

def chkB5 (t N B : Nat) (ta tm : List (List Nat)) (i0 i1 : Nat) (tg : List Bool) (K : Nat) (A : List Nat)
    (bs z : List Bool) : Bool :=
  Nat.ble K (agrH (bitG5 t N B ta tm i0 i1 z) (bitAt tg) 0 tg.length) && agreeB A bs z

/-- The body of L′ on decoded fields. -/
def body5 (t N B : Nat) (ta tm : List (List Nat)) (i0 i1 : Nat) (tg : List Bool) (K : Nat) (A : List Nat)
    (bs jb : List Bool) : Bool :=
  anyS (fun z => chkB5 t N B ta tm i0 i1 tg K A bs z && bitAt z (valM jb)) (allBits (2 ^ jb.length))

theorem len_binT : ∀ t v : Nat, (binT t v).length = t
  | 0, _ => rfl
  | t + 1, v => congrArg Nat.succ (len_binT t (dv 2 v))

theorem len_rvO : ∀ r a : List Bool, (rvO r a).length = r.length + a.length
  | [], a => (Nat.zero_add _).symm
  | c :: r, a => by
    show (rvO r (c :: a)).length = r.length + 1 + a.length
    rw [len_rvO r (c :: a)]
    show r.length + (a.length + 1) = r.length + 1 + a.length
    rw [Nat.add_assoc, Nat.add_comm a.length 1]

theorem len_rvO_nil (r : List Bool) : (rvO r []).length = r.length := len_rvO r []

end LibAccL5Core

#print axioms LibAccL5Core.len_binT
#print axioms LibAccL5Core.len_rvO
#print axioms LibAccL5Core.len_rvO_nil
