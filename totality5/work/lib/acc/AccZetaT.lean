/-
  lib/acc/AccZetaT.lean — T46 shared library, ACC0 groundwork (P vs NP step 3): the zeta transform as one table of
  all 2^n values (Yates), built from the tables of the even and odd parts by one interleaving pass
  (lib/acc/AccZeta zetaR is the value at one point).
    il E O           [E0, E0 + O0, E1, E1 + O1, …]  (one addition per entry of E)
    ilAdds E         number of additions of il E O (= length of E)
    zetaT n f        the table: zetaT (n+1) f = il (zetaT n f_even) (zetaT n f_odd)
    lenI_zetaT       the table has 2^n entries
    zetaT_spec       entry S of zetaT n f is zetaR n f S, for S < 2^n
    tAdds_eq         the additions of the whole table: tAdds n = addZ n (= n · 2^(n−1), lib/acc/AccZeta addZ_eq)
    valsT, valsT_spec  the SYM∘AND values at x = 0 … 2^n − 1 read off the one table (lib/acc/AccSymAnd valsL, same values)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSymAnd

namespace LibAccZetaT
open LibMod LibInt LibAccMultilin LibAccZeta LibAccSymAnd

def il : List Int → List Int → List Int
  | [], _ => []
  | e :: es, O => match O with
    | [] => []
    | o :: os => e :: (e + o) :: il es os

def lenI : List Int → Nat
  | [] => 0
  | _ :: l => lenI l + 1

def nthI : List Int → Nat → Int
  | [], _ => 0
  | a :: l, x => match x with
    | 0 => a
    | x + 1 => nthI l x

/-- the table of all zeta values. -/
def zetaT : Nat → (Nat → Int) → List Int
  | 0, f => [f 0]
  | n + 1, f => il (zetaT n (fun c => f (2 * c))) (zetaT n (fun c => f (2 * c + 1)))

/-- additions used to build the table. -/
def tAdds : Nat → Nat
  | 0 => 0
  | n + 1 => 2 * tAdds n + lenI (zetaT n (fun _ => 0))

theorem lenI_il : ∀ E O : List Int, lenI E = lenI O → lenI (il E O) = 2 * lenI E
  | [], _, _ => rfl
  | _ :: es, [], h => absurd h (fun h => Nat.noConfusion h)
  | _ :: es, _ :: os, h => by
    show lenI (il es os) + 1 + 1 = 2 * (lenI es + 1)
    rw [lenI_il es os (Nat.succ.inj h)]; lib_nat

theorem lenI_zetaT : ∀ n (f : Nat → Int), lenI (zetaT n f) = p2 n
  | 0, _ => rfl
  | n + 1, f => by
    show lenI (il (zetaT n _) (zetaT n _)) = 2 * p2 n
    rw [lenI_il _ _ ((lenI_zetaT n _).trans (lenI_zetaT n _).symm), lenI_zetaT n]

theorem tAdds_eq : ∀ n, tAdds n = addZ n
  | 0 => rfl
  | n + 1 => by show 2 * tAdds n + lenI (zetaT n (fun _ => 0)) = 2 * addZ n + p2 n; rw [tAdds_eq n, lenI_zetaT]

theorem nthI_il_even : ∀ (E O : List Int) a, a < lenI E → lenI E = lenI O → nthI (il E O) (2 * a) = nthI E a
  | [], _, a, h, _ => absurd h (Nat.not_lt_zero a)
  | _ :: _, [], _, _, h => absurd h (fun h => Nat.noConfusion h)
  | _ :: _, _ :: _, 0, _, _ => rfl
  | _ :: es, _ :: os, a + 1, h, hl => by
    rw [show 2 * (a + 1) = 2 * a + 1 + 1 by lib_nat]
    exact nthI_il_even es os a (Nat.lt_of_succ_lt_succ h) (Nat.succ.inj hl)

theorem nthI_il_odd : ∀ (E O : List Int) a, a < lenI E → lenI E = lenI O →
    nthI (il E O) (2 * a + 1) = nthI E a + nthI O a
  | [], _, a, h, _ => absurd h (Nat.not_lt_zero a)
  | _ :: _, [], _, _, h => absurd h (fun h => Nat.noConfusion h)
  | _ :: _, _ :: _, 0, _, _ => rfl
  | _ :: es, _ :: os, a + 1, h, hl => by
    rw [show 2 * (a + 1) + 1 = 2 * a + 1 + 1 + 1 by lib_nat]
    exact nthI_il_odd es os a (Nat.lt_of_succ_lt_succ h) (Nat.succ.inj hl)

theorem split2 (S : Nat) : S = 2 * hf S + bv (b0 S) := by
  have hs := spec 2 S
  have hl := md_lt (Nat.succ_pos 1) S
  unfold hf b0
  generalize md 2 S = r at hs hl ⊢
  match r, hl with
  | 0, _ => exact hs
  | 1, _ => exact hs
  | r + 2, hl => exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hl)) (Nat.not_lt_zero r)

theorem hf_lt {S n : Nat} (h : S < 2 * n) : hf S < n := by
  match Nat.lt_or_ge (hf S) n with
  | Or.inl l => exact l
  | Or.inr g =>
    have e := split2 S
    have : 2 * n ≤ S := e ▸ Nat.le_trans (Nat.mul_le_mul_left 2 g) (Nat.le_add_right _ _)
    exact absurd (Nat.lt_of_lt_of_le h this) (Nat.lt_irrefl S)

/-- **Entry S of the table is the zeta transform at S.** -/
theorem zetaT_spec : ∀ n (f : Nat → Int) S, S < p2 n → nthI (zetaT n f) S = zetaR n f S
  | 0, f, S, h => by
    match S, h with
    | 0, _ => rfl
    | s + 1, h => exact absurd (Nat.lt_of_succ_lt_succ h) (Nat.not_lt_zero s)
  | n + 1, f, S, h => by
    have hl : hf S < p2 n := hf_lt h
    have hL := (lenI_zetaT n (fun c => f (2 * c))).trans (lenI_zetaT n (fun c => f (2 * c + 1))).symm
    have hlt : hf S < lenI (zetaT n (fun c => f (2 * c))) := (lenI_zetaT n _).symm ▸ hl
    show nthI (il (zetaT n _) (zetaT n _)) S = zetaR n (fun c => f (2 * c)) (hf S) + ind (b0 S) * zetaR n (fun c => f (2 * c + 1)) (hf S)
    rw [split2 S]
    cases hb : b0 S with
    | false =>
      show nthI _ (2 * hf S + 0) = _
      rw [Nat.add_zero, nthI_il_even _ _ _ hlt hL, zetaT_spec n _ _ hl, hf_mk, b0_mk]
      show _ = _ + 0 * _; generalize zetaR n (fun c => f (2 * c)) (hf S) = a; generalize zetaR n (fun c => f (2 * c + 1)) (hf S) = b; lib_int
    | true =>
      show nthI _ (2 * hf S + 1) = _
      rw [nthI_il_odd _ _ _ hlt hL, zetaT_spec n _ _ hl, zetaT_spec n _ _ hl]
      rw [hf_mk, b0_mk]
      show _ = _ + 1 * _; generalize zetaR n (fun c => f (2 * c)) (hf S) = a; generalize zetaR n (fun c => f (2 * c + 1)) (hf S) = b; lib_int

def mapG (g : Int → Bool) : List Int → List Bool
  | [] => []
  | a :: l => g a :: mapG g l

theorem nthB_mapG (g : Int → Bool) : ∀ (L : List Int) x, x < lenI L → nthB (mapG g L) x = g (nthI L x)
  | [], x, h => absurd h (Nat.not_lt_zero x)
  | _ :: _, 0, _ => rfl
  | _ :: L, x + 1, h => nthB_mapG g L x (Nat.lt_of_succ_lt_succ h)

theorem lenB_mapG (g : Int → Bool) : ∀ L : List Int, lenB (mapG g L) = lenI L
  | [] => rfl
  | _ :: L => congrArg (· + 1) (lenB_mapG g L)

/-- the SYM∘AND values at x = 0 … 2^n − 1 from one table. -/
def valsT (n : Nat) (ms : List Nat) (g : Int → Bool) : List Bool := mapG g (zetaT n (multF ms))

theorem lenB_valsT (n : Nat) (ms : List Nat) (g : Int → Bool) : lenB (valsT n ms g) = p2 n :=
  (lenB_mapG g _).trans (lenI_zetaT n _)

/-- **Entry x of the one-table output is g of the number of AND gates true at x.** -/
theorem valsT_spec (n : Nat) (ms : List Nat) (g : Int → Bool) (h : AllLt (p2 n) ms) (x : Nat) (hx : x < p2 n) :
    nthB (valsT n ms g) x = g (cntL n x ms) := by
  unfold valsT
  rw [nthB_mapG g _ x ((lenI_zetaT n _).symm ▸ hx), zetaT_spec n _ x hx, zeta_count n x ms h]

end LibAccZetaT


#print axioms LibAccZetaT.il
#print axioms LibAccZetaT.lenI
#print axioms LibAccZetaT.nthI
#print axioms LibAccZetaT.zetaT
#print axioms LibAccZetaT.tAdds
#print axioms LibAccZetaT.lenI_il
#print axioms LibAccZetaT.lenI_zetaT
#print axioms LibAccZetaT.tAdds_eq
#print axioms LibAccZetaT.nthI_il_even
#print axioms LibAccZetaT.nthI_il_odd
#print axioms LibAccZetaT.split2
#print axioms LibAccZetaT.hf_lt
#print axioms LibAccZetaT.zetaT_spec
#print axioms LibAccZetaT.mapG
#print axioms LibAccZetaT.nthB_mapG
#print axioms LibAccZetaT.lenB_mapG
#print axioms LibAccZetaT.valsT
#print axioms LibAccZetaT.lenB_valsT
#print axioms LibAccZetaT.valsT_spec
