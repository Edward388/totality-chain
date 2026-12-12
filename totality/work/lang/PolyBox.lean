/-
  lang/PolyBox — the monic integer polynomials in finite boxes (LGL P2d-0, T4, Tr23f-1: the closure of the tower
  runs through all monic integer polynomials, level by level). box m is the explicit list of the monic polynomials
  t ++ [1] with |t| ≤ m and all coefficients of absolute value ≤ m; every monic integer polynomial lies, after
  trimming its top zeros, in some box:
      Monic p  ⇒  ∃ m t,  trimZ p = t ++ [1]  ∧  t ++ [1] ∈ box m.                                   (box_cover)
    sub_self_add, add_sub_r, le_dest, intL, mem_intL, mem_allL_of, box, mem_box, last_split, hgt, hgt_le, box_cover
  Lean 4 core plus lang/ElemList; proofs by hand (lib_nat), no axioms.
-/
import lang.ElemList
import lib.Semi

namespace PolyBox

open NumField (ZP trimZ lead Monic)

theorem sub_self_add : ∀ (m a : Nat), m - (a + m) = 0
  | 0, a => Nat.zero_sub a
  | m + 1, a => (Nat.succ_sub_succ m (a + m)).trans (sub_self_add m a)

theorem add_sub_r : ∀ (m a : Nat), (a + m) - m = a
  | 0, _ => rfl
  | m + 1, a => (Nat.succ_sub_succ (a + m) m).trans (add_sub_r m a)

theorem le_dest : ∀ (i d : Nat), i ≤ d → Exists fun r => d = i + r
  | 0, d, _ => ⟨d, (by lib_nat : d = 0 + d)⟩
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | i + 1, d + 1, h =>
    match le_dest i d (Nat.le_of_succ_le_succ h) with
    | ⟨r, e⟩ => ⟨r, by rw [e]; lib_nat⟩

/-- the integers −m, …, m. -/
def intL (m : Nat) : List Int := (RatGood.natL (m + m + 1)).map (fun k => Int.subNatNat k m)

theorem mem_intL (m : Nat) : ∀ c : Int, c.natAbs ≤ m → c ∈ intL m
  | Int.ofNat a, h => by
    have e : Int.subNatNat (a + m) m = Int.ofNat a := by
      show (match m - (a + m) with
        | 0 => Int.ofNat (a + m - m)
        | Nat.succ k => Int.negSucc k) = Int.ofNat a
      rw [sub_self_add, add_sub_r]
    rw [← e]
    exact FinFac.mem_map_of _ _ _ (FinFac.mem_natL _ _ (Nat.lt_succ_of_le (Nat.add_le_add_right h m)))
  | Int.negSucc b, h => by
    obtain ⟨r, hr⟩ := le_dest (b + 1) m h
    have e : Int.subNatNat r m = Int.negSucc b := by
      rw [hr]
      show (match b + 1 + r - r with
        | 0 => Int.ofNat (r - (b + 1 + r))
        | Nat.succ k => Int.negSucc k) = Int.negSucc b
      rw [add_sub_r]
    rw [← e]
    refine FinFac.mem_map_of _ _ _ (FinFac.mem_natL _ _ (Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_left r (b + 1)) ?_)))
    rw [← hr]
    exact Nat.le_add_left m m

theorem mem_allL_of {X : Type} (E : List X) : ∀ t : List X, (∀ c, c ∈ t → c ∈ E) → t ∈ FinFac.allL E t.length
  | [], _ => List.Mem.head _
  | a :: t, h => FinFac.mem_ext1 a t (FinFac.allL E t.length) (mem_allL_of E t (fun c hc => h c (List.Mem.tail _ hc))) E
      (h a (List.Mem.head _))

/-- the monic integer polynomials t ++ [1] with |t| ≤ m and coefficients in [−m, m]. -/
def box (m : Nat) : List ZP :=
  ElemList.cat ((RatGood.natL (m + 1)).map (fun e => (FinFac.allL (intL m) e).map (fun t => t ++ [1])))

theorem mem_box (m : Nat) (t : List Int) (ht : t.length ≤ m) (hc : ∀ c, c ∈ t → c.natAbs ≤ m) : t ++ [1] ∈ box m := by
  have h1 : t ∈ FinFac.allL (intL m) t.length := mem_allL_of (intL m) t (fun c hc' => mem_intL m c (hc c hc'))
  exact ElemList.mem_cat (t ++ [1]) ((FinFac.allL (intL m) t.length).map (fun t => t ++ [1]))
    (FinFac.mem_map_of (fun t => t ++ [1]) t _ h1) _
    (FinFac.mem_map_of (fun e => (FinFac.allL (intL m) e).map (fun t => t ++ [1])) t.length _
      (FinFac.mem_natL _ _ (Nat.lt_succ_of_le ht)))

theorem last_split : ∀ l : List Int, l.getLastD 0 = 1 → Exists fun t => l = t ++ [1]
  | [], h => Nat.noConfusion (Int.ofNat.inj h)
  | [a], h => ⟨[], by
      have e : a = 1 := h
      rw [e]
      rfl⟩
  | a :: b :: l, h =>
    match last_split (b :: l) h with
    | ⟨t, e⟩ => ⟨a :: t, by rw [e]; rfl⟩

/-- the sum of the absolute values of the coefficients. -/
def hgt : List Int → Nat
  | [] => 0
  | c :: t => c.natAbs + hgt t

theorem hgt_le : ∀ (t : List Int) (c : Int), c ∈ t → c.natAbs ≤ hgt t
  | [], c, h => (IrrProd.nil_false c h).elim
  | a :: t, c, h => by
    cases h with
    | head => exact Nat.le_add_right _ _
    | tail _ h2 => exact Nat.le_trans (hgt_le t c h2) (Nat.le_add_left _ _)

/-- **every monic integer polynomial lies in a box** (after trimming its top zeros). -/
theorem box_cover (p : ZP) (hp : Monic p) : Exists fun m : Nat => Exists fun t : List Int =>
    trimZ p = t ++ [1] ∧ t ++ [1] ∈ box m := by
  obtain ⟨t, e⟩ := last_split (trimZ p) hp
  exact ⟨t.length + hgt t, t, e, mem_box _ t (Nat.le_add_right _ _)
    (fun c hc => Nat.le_trans (hgt_le t c hc) (Nat.le_add_left _ _))⟩

end PolyBox

#print axioms PolyBox.sub_self_add
#print axioms PolyBox.add_sub_r
#print axioms PolyBox.le_dest
#print axioms PolyBox.intL
#print axioms PolyBox.mem_intL
#print axioms PolyBox.mem_allL_of
#print axioms PolyBox.box
#print axioms PolyBox.mem_box
#print axioms PolyBox.last_split
#print axioms PolyBox.hgt
#print axioms PolyBox.hgt_le
#print axioms PolyBox.box_cover
