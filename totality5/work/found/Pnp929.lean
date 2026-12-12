/-
  T330 piece 929. found/Pnp929 -- circuit codes evaluated by the stack machine (route (a)-3, CVP in
  P_RM, step 2: the whole circuit, wire by wire, and the circuit value of a description).

  From the gate-bit mode on encCa C r with wire values vs, exactly cstC C steps reach the done mode
  with code r, the same stack and wire values accC x vs C (run_circ); the done mode is a fixed
  point (itS_dn). cvpS x n d reads the output wire o in unary, runs n steps from the gate-bit mode
  and reads wire o; for n >= cstC C it is the value of wire o of C (cvpS_encD), and
  cstC C <= 3 mxN C + 2 |C| + 1 (cstC_le).
    * cstC, outS, cvpS; itS_dn, run_circ, itS_mono, cvpS_encD, ar4, cstC_le.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp926
import found.Pnp765

namespace Found.Pnp929

open Found.Pnp314 (FmV evV)
open Found.Pnp679 (Circ rdW rdV accC evalC)
open Found.Pnp760 (unA encFa encCa encD decU decU_unA)
open Found.Pnp772 (nodesF mxN)
open Found.Pnp926 (Fr Md St stepF itS cst itS_add itS_one run_enc cst_le)

def cstC : Circ -> Nat
  | [] => 1
  | g :: C => cst g + 2 + cstC C

def outS (o : Nat) : Option St -> Bool
  | none => false
  | some s => match s.md with
    | .rd => false
    | .rt => false
    | .gp => false
    | .dn => rdW s.vs o

def cvpS (x : Nat -> Bool) (n : Nat) (d : List Bool) : Bool :=
  match decU d with
  | none => false
  | some (o, r) => outS o (itS x n ⟨.gp, false, r, [], []⟩)

theorem itS_dn (x : Nat -> Bool) (v : Bool) (c : List Bool) (K : List Fr) (vs : List Bool) :
    forall n, itS x n ⟨.dn, v, c, K, vs⟩ = some ⟨.dn, v, c, K, vs⟩
  | 0 => rfl
  | n + 1 => itS_dn x v c K vs n

theorem run_circ (x : Nat -> Bool) : forall (C : Circ) (r : List Bool) (v : Bool) (K : List Fr) (vs : List Bool),
    Exists fun v' => itS x (cstC C) ⟨.gp, v, encCa C r, K, vs⟩ = some ⟨.dn, v', r, K, accC x vs C⟩
  | [], r, v, K, vs => ⟨v, itS_one x _ _ rfl⟩
  | g :: C, r, v, K, vs => by
    have h1 : itS x 1 ⟨.gp, v, encCa (g :: C) r, K, vs⟩ = some ⟨.rd, v, encFa g (encCa C r), .gt :: K, vs⟩ :=
      itS_one x _ _ rfl
    have h2 := run_enc x vs g (encCa C r) v (.gt :: K)
    have h3 : itS x 1 ⟨.rt, evV (rdV x vs) g, encCa C r, .gt :: K, vs⟩ =
        some ⟨.gp, evV (rdV x vs) g, encCa C r, K, vs ++ [evV (rdV x vs) g]⟩ := itS_one x _ _ rfl
    obtain ⟨v', h4⟩ := run_circ x C r (evV (rdV x vs) g) K (vs ++ [evV (rdV x vs) g])
    refine ⟨v', ?_⟩
    show itS x (cst g + 2 + cstC C) _ = _
    have e : cst g + 2 + cstC C = 1 + (cst g + (1 + cstC C)) := by
      rw [Nat.add_comm 1 (cst g + (1 + cstC C)), Nat.add_assoc (cst g) (1 + cstC C) 1,
        Nat.add_comm 1 (cstC C), Nat.add_assoc (cstC C) 1 1, Nat.add_comm (cstC C) 2, <- Nat.add_assoc]
    rw [e, itS_add x 1 _ _ _ h1, itS_add x (cst g) _ _ _ h2, itS_add x 1 _ _ _ h3, h4]
    rfl

theorem itS_mono (x : Nat -> Bool) (n m : Nat) (s : St) (v : Bool) (c : List Bool) (K : List Fr) (vs : List Bool)
    (h : itS x n s = some ⟨.dn, v, c, K, vs⟩) : itS x (n + m) s = some ⟨.dn, v, c, K, vs⟩ := by
  rw [itS_add x n m s _ h, itS_dn]

theorem cvpS_encD (x : Nat -> Bool) (C : Circ) (o n : Nat) (hn : cstC C <= n) :
    cvpS x n (encD C o) = rdW (evalC x C) o := by
  show (match decU (unA o (encCa C [])) with
    | none => false
    | some (o, r) => outS o (itS x n ⟨.gp, false, r, [], []⟩)) = _
  rw [decU_unA]
  show outS o (itS x n ⟨.gp, false, encCa C [], [], []⟩) = _
  obtain ⟨v', h⟩ := run_circ x C [] false [] []
  obtain ⟨m, hm⟩ := Found.Pnp765.le_ex _ _ hn
  rw [hm, itS_mono x _ m _ v' [] [] _ h]
  rfl

theorem ar4 (a b c : Nat) : a + b + (c + 2) + 1 = a + 2 + (b + c + 1) := by
  rw [← Nat.add_assoc (a + b) c 2]
  show a + b + c + 2 + 1 = (a + 2 + (b + c)) + 1
  rw [Nat.add_assoc a 2 (b + c), Nat.add_comm 2 (b + c), ← Nat.add_assoc a (b + c) 2, ← Nat.add_assoc a b c]

theorem cstC_le : forall C : Circ, cstC C <= 3 * mxN C + 2 * C.length + 1
  | [] => Nat.le_refl 1
  | g :: C => by
    show cst g + 2 + cstC C <= 3 * (nodesF g + mxN C) + 2 * (C.length + 1) + 1
    have h1 := cst_le g
    have h2 := cstC_le C
    rw [Nat.mul_add, Nat.mul_succ]
    rw [ar4 (3 * nodesF g) (3 * mxN C) (2 * C.length)]
    exact Nat.add_le_add (Nat.add_le_add_right h1 2) h2

end Found.Pnp929

#print axioms Found.Pnp929.itS_dn
#print axioms Found.Pnp929.run_circ
#print axioms Found.Pnp929.itS_mono
#print axioms Found.Pnp929.cvpS_encD
#print axioms Found.Pnp929.ar4
#print axioms Found.Pnp929.cstC_le
