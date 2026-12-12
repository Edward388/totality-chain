/-
  T330 piece 418. found/Pnp418 -- circuits with shared gates: unfolding a circuit of depth d + 1
  and fan-in at most m into a formula of size at most (m + 1)^(d+1), and parity
  (route W: sixtieth piece).

  A circuit is a list G of gates (kind: true = OR, false = AND; inputs: literals or other gates by
  index). Its value at depth f from a reference o is the value of the formula unf f G o, which
  follows the inputs for f levels (a gate beyond depth f reads as a fixed literal, so unf f G o is
  the circuit of depth f). The unfolding has depth at most f (dp_unf), at most (m + 1)^f nodes when
  every gate has at most m inputs (sz_unf), and its variables are those of the circuit
  (vars_unf). With Pnp417.parity_formula: a circuit of depth d + 1 with fan-in at most m and
  (m + 1)^(d+1) <= 2^(r+1) does not compute parity of n >= K r q 1 (2d + 2) + (r + 1) bits
  (circuit_parity). Since m is at most the number of gates S and n <= (16 (r + 1) + 2)^(2d+2)
  (q + r + 1) (Pnp415.K_bound), this is the bound S >= 2^((r+1)/(d+1)) - 1 with r of order
  n^(1/(2d+2)).
    * Ref, Gate, getG, AllG, AllR, gAC, mapR, unf, VarsR;
    * getG_all, allL_mapR, dp_unf, szL_mapR, sz_unf, varsL_mapR, vars_unf, circuit_parity.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp417

namespace Found.Pnp418

open Found.RootComp (Lit)
open Found.Pnp417 (AC evA sz szL VarsLt VarsLtL AllL DpLe dbl parity_formula)
open Found.Pnp415 (K)
open Found.Pnp217 (parN)

/-- An input of a gate: a literal or a gate by index. -/
inductive Ref : Type where
  | inp : Lit -> Ref
  | gate : Nat -> Ref

/-- A gate: kind (true: OR, false: AND) and inputs. -/
abbrev Gate := Bool × List Ref

def getG : List Gate -> Nat -> Option Gate
  | [], _ => none
  | g :: _, 0 => some g
  | _ :: G, k + 1 => getG G k

def AllG (P : Gate -> Prop) : List Gate -> Prop
  | [] => True
  | g :: G => P g /\ AllG P G

def AllR (P : Ref -> Prop) : List Ref -> Prop
  | [] => True
  | r :: l => P r /\ AllR P l

def mapR (h : Ref -> AC) : List Ref -> List AC
  | [] => []
  | r :: l => h r :: mapR h l

def gAC (h : Ref -> AC) : Option Gate -> AC
  | none => .gor []
  | some (true, rs) => .gor (mapR h rs)
  | some (false, rs) => .gand (mapR h rs)

/-- The formula of depth f read from reference o. -/
def unf : Nat -> List Gate -> Ref -> AC
  | 0, _, .inp x => .lit x
  | 0, _, .gate _ => .lit (true, 0)
  | _ + 1, _, .inp x => .lit x
  | f + 1, G, .gate k => gAC (fun r => unf f G r) (getG G k)

def VarsR (n : Nat) : Ref -> Prop
  | .inp x => x.2 < n
  | .gate _ => True

theorem getG_all (P : Gate -> Prop) : forall (G : List Gate) (k : Nat) (g : Gate),
    AllG P G -> getG G k = some g -> P g
  | [], _, _, _, h => nomatch h
  | g' :: _, 0, g, hG, h => by
    cases h
    exact hG.1
  | _ :: G, k + 1, g, hG, h => getG_all P G k g hG.2 h

theorem allL_mapR (P : AC -> Prop) (h : Ref -> AC) (hh : forall r, P (h r)) :
    forall l : List Ref, AllL P (mapR h l)
  | [] => True.intro
  | r :: l => ⟨hh r, allL_mapR P h hh l⟩

/-- The unfolding has depth at most f. -/
theorem dp_unf : forall (f : Nat) (G : List Gate) (o : Ref), DpLe f (unf f G o)
  | 0, _, .inp _ => True.intro
  | 0, _, .gate _ => True.intro
  | _ + 1, _, .inp _ => True.intro
  | f + 1, G, .gate k => by
    show DpLe (f + 1) (gAC (fun r => unf f G r) (getG G k))
    cases getG G k with
    | none => exact True.intro
    | some g =>
      cases g with
      | mk b rs =>
        cases b with
        | true => exact allL_mapR _ _ (fun r => dp_unf f G r) rs
        | false => exact allL_mapR _ _ (fun r => dp_unf f G r) rs

theorem szL_mapR (h : Ref -> AC) (B : Nat) (hh : forall r, sz (h r) <= B) :
    forall l : List Ref, szL (mapR h l) <= l.length * B
  | [] => Nat.le_of_eq (Nat.zero_mul B).symm
  | r :: l => by
    show sz (h r) + szL (mapR h l) <= (l.length + 1) * B
    rw [Nat.succ_mul, Nat.add_comm (l.length * B)]
    exact Nat.add_le_add (hh r) (szL_mapR h B hh l)

theorem pow_pos' (m : Nat) : forall f : Nat, 1 <= (m + 1) ^ f
  | 0 => Nat.le_refl 1
  | f + 1 => Nat.le_trans (pow_pos' m f)
      (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ (Nat.le_add_left 1 m)))

/-- At most (m + 1)^f nodes when every gate has at most m inputs. -/
theorem sz_unf (m : Nat) (G : List Gate) (hG : AllG (fun g => g.2.length <= m) G) :
    forall (f : Nat) (o : Ref), sz (unf f G o) <= (m + 1) ^ f
  | 0, .inp _ => Nat.le_refl 1
  | 0, .gate _ => Nat.le_refl 1
  | f + 1, .inp _ => pow_pos' m (f + 1)
  | f + 1, .gate k => by
    show sz (gAC (fun r => unf f G r) (getG G k)) <= (m + 1) ^ f * m + (m + 1) ^ f
    cases hg : getG G k with
    | none => exact Nat.le_trans (pow_pos' m f) (Nat.le_add_left _ _)
    | some g =>
      have hm : g.2.length <= m := getG_all _ G k g hG hg
      cases g with
      | mk b rs =>
        have h1 : szL (mapR (fun r => unf f G r) rs) <= (m + 1) ^ f * m := by
          refine Nat.le_trans (szL_mapR _ ((m + 1) ^ f) (fun r => sz_unf m G hG f r) rs) ?_
          rw [Nat.mul_comm ((m + 1) ^ f)]
          exact Nat.mul_le_mul_right _ hm
        cases b with
        | true => exact Nat.add_le_add h1 (pow_pos' m f)
        | false => exact Nat.add_le_add h1 (pow_pos' m f)

theorem varsL_mapR (n : Nat) (h : Ref -> AC) (hh : forall r, VarsR n r -> VarsLt n (h r)) :
    forall l : List Ref, AllR (VarsR n) l -> VarsLtL n (mapR h l)
  | [], _ => True.intro
  | r :: l, hl => ⟨hh r hl.1, varsL_mapR n h hh l hl.2⟩

/-- The unfolding uses the variables of the circuit. -/
theorem vars_unf (n : Nat) (hn : 0 < n) (G : List Gate) (hG : AllG (fun g => AllR (VarsR n) g.2) G) :
    forall (f : Nat) (o : Ref), VarsR n o -> VarsLt n (unf f G o)
  | 0, .inp _, h => h
  | 0, .gate _, _ => hn
  | _ + 1, .inp _, h => h
  | f + 1, .gate k, _ => by
    show VarsLt n (gAC (fun r => unf f G r) (getG G k))
    cases hg : getG G k with
    | none => exact True.intro
    | some g =>
      have hr : AllR (VarsR n) g.2 := getG_all _ G k g hG hg
      cases g with
      | mk b rs =>
        cases b with
        | true => exact varsL_mapR n _ (fun r hr' => vars_unf n hn G hG f r hr') rs hr
        | false => exact varsL_mapR n _ (fun r hr' => vars_unf n hn G hG f r hr') rs hr

/-- No circuit of depth d + 1 and fan-in at most m with (m + 1)^(d+1) <= 2^(r+1) computes parity of
  n = K r q 1 (2d + 2) + (r + 1) + e bits. -/
theorem circuit_parity (r q d e m : Nat) (G : List Gate) (o : Ref)
    (hfan : AllG (fun g => g.2.length <= m) G) (hsize : (m + 1) ^ (d + 1) <= 2 ^ (r + 1))
    (hvG : AllG (fun g => AllR (VarsR (K r q 1 (dbl d + 1 + 1) + (r + 1) + e)) g.2) G)
    (hvo : VarsR (K r q 1 (dbl d + 1 + 1) + (r + 1) + e) o)
    (hf : forall a, evA a (unf (d + 1) G o) = parN a (K r q 1 (dbl d + 1 + 1) + (r + 1) + e)) : False :=
  parity_formula r q d e (unf (d + 1) G o) (dp_unf (d + 1) G o)
    (Nat.le_trans (sz_unf m G hfan (d + 1) o) hsize)
    (vars_unf _ (Nat.lt_of_lt_of_le (Nat.zero_lt_succ r) (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ e)))
      G hvG (d + 1) o hvo) hf

end Found.Pnp418

#print axioms Found.Pnp418.getG_all
#print axioms Found.Pnp418.allL_mapR
#print axioms Found.Pnp418.dp_unf
#print axioms Found.Pnp418.szL_mapR
#print axioms Found.Pnp418.pow_pos'
#print axioms Found.Pnp418.sz_unf
#print axioms Found.Pnp418.varsL_mapR
#print axioms Found.Pnp418.vars_unf
#print axioms Found.Pnp418.circuit_parity
