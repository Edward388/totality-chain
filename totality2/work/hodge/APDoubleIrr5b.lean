/-
  hodge/APDoubleIrr5b.lean — T41 cycle 315 (goal G53): the d = 5 APDouble character with start a = 3, 7, 9,
  [a, a+2p, a+4p, a+6p, a+8p, 5a+5p, 10p−10a] in m = 10p, is irreducible for every p from an explicit bound on
  (both parities), by the two-unit reflection of APDoubleIrr5 (t₂ = 1 + 5p or 2 + 5p; rows computed in Python).
    unit2, unit4   t odd, 2t = m + 2 (resp. m + 4) ⇒ gcd t m = 1      (general forms of APDoubleIrr5.unitE/O)
-/
import hodge.APDoubleIrr5
import lib.LinNorm

namespace APDoubleIrr5b
open Indecomp APPairIrrGen APDoubleIrr5 UnitMul

theorem unit2 (t n2 : Nat) (hrel : t + t = (n2 + 2) + 2) (hodd : ∀ i, t ≠ 2 * i) : Nat.gcd t (n2 + 2) = 1 := by
  have ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := gcd_dvd t (n2 + 2)
  generalize Nat.gcd t (n2 + 2) = g at hi hj ⊢
  have ⟨k, hk⟩ := unit_of_rel _ _ 2 g hrel ⟨i, hi⟩ ⟨j, hj⟩
  cases g with
  | zero => rw [Nat.zero_mul] at hk; exact Nat.noConfusion hk
  | succ g =>
    cases g with
    | zero => rfl
    | succ g =>
      cases g with
      | zero => exact absurd hi (hodd i)
      | succ g =>
        cases k with
        | zero => rw [Nat.mul_zero] at hk; exact Nat.noConfusion hk
        | succ k =>
          have : 2 = g + 3 + (g + 3) * k := by rw [hk]; lib_nat
          exact absurd (this ▸ Nat.le_add_right (g + 3) _) (fun h => Nat.lt_irrefl 2 (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) (Nat.le_add_left 3 g)) h))

theorem unit4 (t n2 : Nat) (hrel : t + t = (n2 + 2) + 4) (hodd : ∀ i, t ≠ 2 * i) : Nat.gcd t (n2 + 2) = 1 := by
  have ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := gcd_dvd t (n2 + 2)
  generalize Nat.gcd t (n2 + 2) = g at hi hj ⊢
  have ⟨k, hk⟩ := unit_of_rel _ _ 4 g hrel ⟨i, hi⟩ ⟨j, hj⟩
  cases g with
  | zero => rw [Nat.zero_mul] at hk; exact Nat.noConfusion hk
  | succ g =>
    cases g with
    | zero => rfl
    | succ g =>
      cases g with
      | zero => exact absurd hi (hodd i)
      | succ g =>
        cases g with
        | zero =>
          cases k with
          | zero => exact Nat.noConfusion hk
          | succ k => cases k with
            | zero => exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hk)))
            | succ k =>
              have : 4 = 6 + 3 * k := by rw [hk]; lib_nat
              exact absurd (this ▸ Nat.le_add_right 6 _) (fun h => Nat.lt_irrefl 4 (Nat.lt_of_lt_of_le (Nat.le_add_left 5 0 |> Nat.lt_of_lt_of_le (Nat.lt_succ_self 4)) (Nat.le_trans (Nat.le_add_left 5 1) h)))
        | succ g =>
          cases g with
          | zero => exact absurd (show t = 2 * (2 * i) by rw [hi]; lib_nat) (hodd _)
          | succ g =>
            cases k with
            | zero => rw [Nat.mul_zero] at hk; exact Nat.noConfusion hk
            | succ k =>
              have : 4 = g + 5 + (g + 5) * k := by rw [hk]; lib_nat
              exact absurd (this ▸ Nat.le_add_right (g + 5) _) (fun h => Nat.lt_irrefl 4 (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self 4) (Nat.le_add_left 5 g)) h))


def co_a3e : List Row := [((3,0), (133,10), (1,0)), ((55,4), (185,14), (27,2)), ((107,8), (237,18), (53,4)), ((159,12), (29,2), (80,6)), ((211,16), (81,6), (106,8)), ((145,10), (15,0), (73,5)), ((230,20), (230,20), (115,10))]

set_option maxRecDepth 20000 in
theorem co_a3e_ok : co_a3e.all (okRow 131 10 260 20) = true ∧ (splitsG co_a3e).all (chk2 260 20) = true := ⟨rfl, rfl⟩

theorem a3e (r : Nat) : indec (258 + 20 * r + 2) (co_a3e.map (evE r)) = true :=
  indec_two (258 + 20 * r) 131 10 260 20 r (show 260 + 20*(r) = 258 + 20*(r) + 2 from LinNorm.sound [r] 1 (.add (.lit 260) (.smul 20 (.var 0))) (.add (.add (.lit 258) (.smul 20 (.var 0))) (.lit 2)) rfl)
    (unit2 _ _ (show 131 + 10*(r) + (131 + 10*(r)) = 258 + 20*(r) + 2 + 2 from LinNorm.sound [r] 1 (.add (.add (.lit 131) (.smul 10 (.var 0))) (.add (.lit 131) (.smul 10 (.var 0)))) (.add (.add (.add (.lit 258) (.smul 20 (.var 0))) (.lit 2)) (.lit 2)) rfl)
      (fun i h => odd_not_even (65 + 5 * r) i (by rw [← h]; exact (show 2*(65 + 5*(r)) + 1 = 131 + 10*(r) from LinNorm.sound [r] 1 (.add (.smul 2 (.add (.lit 65) (.smul 5 (.var 0)))) (.lit 1)) (.add (.lit 131) (.smul 10 (.var 0))) rfl))))
    (by rw [(show 258 + 20*(r) + 2 = 131 + 10*(r) + (129 + 10*(r)) from LinNorm.sound [r] 1 (.add (.add (.lit 258) (.smul 20 (.var 0))) (.lit 2)) (.add (.add (.lit 131) (.smul 10 (.var 0))) (.add (.lit 129) (.smul 10 (.var 0)))) rfl)]; exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (Nat.succ_pos 128) (Nat.le_add_right 129 _)))
    co_a3e co_a3e_ok.1 co_a3e_ok.2


def co_a3o : List Row := [((3,0), (61,10), (1,0)), ((25,4), (105,18), (12,2)), ((47,8), (39,6), (24,4)), ((69,12), (83,14), (35,6)), ((91,16), (17,2), (47,8)), ((70,10), (30,0), (36,5)), ((80,20), (50,20), (41,10))]

set_option maxRecDepth 20000 in
theorem co_a3o_ok : co_a3o.all (okRow 57 10 110 20) = true ∧ (splitsG co_a3o).all (chk2 110 20) = true := ⟨rfl, rfl⟩

theorem a3o (r : Nat) : indec (108 + 20 * r + 2) (co_a3o.map (evE r)) = true :=
  indec_two (108 + 20 * r) 57 10 110 20 r (show 110 + 20*(r) = 108 + 20*(r) + 2 from LinNorm.sound [r] 1 (.add (.lit 110) (.smul 20 (.var 0))) (.add (.add (.lit 108) (.smul 20 (.var 0))) (.lit 2)) rfl)
    (unit4 _ _ (show 57 + 10*(r) + (57 + 10*(r)) = 108 + 20*(r) + 2 + 4 from LinNorm.sound [r] 1 (.add (.add (.lit 57) (.smul 10 (.var 0))) (.add (.lit 57) (.smul 10 (.var 0)))) (.add (.add (.add (.lit 108) (.smul 20 (.var 0))) (.lit 2)) (.lit 4)) rfl)
      (fun i h => odd_not_even (28 + 5 * r) i (by rw [← h]; exact (show 2*(28 + 5*(r)) + 1 = 57 + 10*(r) from LinNorm.sound [r] 1 (.add (.smul 2 (.add (.lit 28) (.smul 5 (.var 0)))) (.lit 1)) (.add (.lit 57) (.smul 10 (.var 0))) rfl))))
    (by rw [(show 108 + 20*(r) + 2 = 57 + 10*(r) + (53 + 10*(r)) from LinNorm.sound [r] 1 (.add (.add (.lit 108) (.smul 20 (.var 0))) (.lit 2)) (.add (.add (.lit 57) (.smul 10 (.var 0))) (.add (.lit 53) (.smul 10 (.var 0)))) rfl)]; exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (Nat.succ_pos 52) (Nat.le_add_right 53 _)))
    co_a3o co_a3o_ok.1 co_a3o_ok.2


def co_a7e : List Row := [((7,0), (297,10), (3,0)), ((123,4), (413,14), (61,2)), ((239,8), (529,18), (119,4)), ((355,12), (65,2), (178,6)), ((471,16), (181,6), (236,8)), ((325,10), (35,0), (163,5)), ((510,20), (510,20), (255,10))]

set_option maxRecDepth 20000 in
theorem co_a7e_ok : co_a7e.all (okRow 291 10 580 20) = true ∧ (splitsG co_a7e).all (chk2 580 20) = true := ⟨rfl, rfl⟩

theorem a7e (r : Nat) : indec (578 + 20 * r + 2) (co_a7e.map (evE r)) = true :=
  indec_two (578 + 20 * r) 291 10 580 20 r (show 580 + 20*(r) = 578 + 20*(r) + 2 from LinNorm.sound [r] 1 (.add (.lit 580) (.smul 20 (.var 0))) (.add (.add (.lit 578) (.smul 20 (.var 0))) (.lit 2)) rfl)
    (unit2 _ _ (show 291 + 10*(r) + (291 + 10*(r)) = 578 + 20*(r) + 2 + 2 from LinNorm.sound [r] 1 (.add (.add (.lit 291) (.smul 10 (.var 0))) (.add (.lit 291) (.smul 10 (.var 0)))) (.add (.add (.add (.lit 578) (.smul 20 (.var 0))) (.lit 2)) (.lit 2)) rfl)
      (fun i h => odd_not_even (145 + 5 * r) i (by rw [← h]; exact (show 2*(145 + 5*(r)) + 1 = 291 + 10*(r) from LinNorm.sound [r] 1 (.add (.smul 2 (.add (.lit 145) (.smul 5 (.var 0)))) (.lit 1)) (.add (.lit 291) (.smul 10 (.var 0))) rfl))))
    (by rw [(show 578 + 20*(r) + 2 = 291 + 10*(r) + (289 + 10*(r)) from LinNorm.sound [r] 1 (.add (.add (.lit 578) (.smul 20 (.var 0))) (.lit 2)) (.add (.add (.lit 291) (.smul 10 (.var 0))) (.add (.lit 289) (.smul 10 (.var 0)))) rfl)]; exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (Nat.succ_pos 288) (Nat.le_add_right 289 _)))
    co_a7e co_a7e_ok.1 co_a7e_ok.2


def co_a7o : List Row := [((7,0), (129,10), (3,0)), ((53,4), (221,18), (26,2)), ((99,8), (83,6), (50,4)), ((145,12), (175,14), (73,6)), ((191,16), (37,2), (97,8)), ((150,10), (70,0), (76,5)), ((160,20), (90,20), (81,10))]

set_option maxRecDepth 20000 in
theorem co_a7o_ok : co_a7o.all (okRow 117 10 230 20) = true ∧ (splitsG co_a7o).all (chk2 230 20) = true := ⟨rfl, rfl⟩

theorem a7o (r : Nat) : indec (228 + 20 * r + 2) (co_a7o.map (evE r)) = true :=
  indec_two (228 + 20 * r) 117 10 230 20 r (show 230 + 20*(r) = 228 + 20*(r) + 2 from LinNorm.sound [r] 1 (.add (.lit 230) (.smul 20 (.var 0))) (.add (.add (.lit 228) (.smul 20 (.var 0))) (.lit 2)) rfl)
    (unit4 _ _ (show 117 + 10*(r) + (117 + 10*(r)) = 228 + 20*(r) + 2 + 4 from LinNorm.sound [r] 1 (.add (.add (.lit 117) (.smul 10 (.var 0))) (.add (.lit 117) (.smul 10 (.var 0)))) (.add (.add (.add (.lit 228) (.smul 20 (.var 0))) (.lit 2)) (.lit 4)) rfl)
      (fun i h => odd_not_even (58 + 5 * r) i (by rw [← h]; exact (show 2*(58 + 5*(r)) + 1 = 117 + 10*(r) from LinNorm.sound [r] 1 (.add (.smul 2 (.add (.lit 58) (.smul 5 (.var 0)))) (.lit 1)) (.add (.lit 117) (.smul 10 (.var 0))) rfl))))
    (by rw [(show 228 + 20*(r) + 2 = 117 + 10*(r) + (113 + 10*(r)) from LinNorm.sound [r] 1 (.add (.add (.lit 228) (.smul 20 (.var 0))) (.lit 2)) (.add (.add (.lit 117) (.smul 10 (.var 0))) (.add (.lit 113) (.smul 10 (.var 0)))) rfl)]; exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (Nat.succ_pos 112) (Nat.le_add_right 113 _)))
    co_a7o co_a7o_ok.1 co_a7o_ok.2


def co_a9e : List Row := [((9,0), (379,10), (4,0)), ((157,4), (527,14), (78,2)), ((305,8), (675,18), (152,4)), ((453,12), (83,2), (227,6)), ((601,16), (231,6), (301,8)), ((415,10), (45,0), (208,5)), ((650,20), (650,20), (325,10))]

set_option maxRecDepth 20000 in
theorem co_a9e_ok : co_a9e.all (okRow 371 10 740 20) = true ∧ (splitsG co_a9e).all (chk2 740 20) = true := ⟨rfl, rfl⟩

theorem a9e (r : Nat) : indec (738 + 20 * r + 2) (co_a9e.map (evE r)) = true :=
  indec_two (738 + 20 * r) 371 10 740 20 r (show 740 + 20*(r) = 738 + 20*(r) + 2 from LinNorm.sound [r] 1 (.add (.lit 740) (.smul 20 (.var 0))) (.add (.add (.lit 738) (.smul 20 (.var 0))) (.lit 2)) rfl)
    (unit2 _ _ (show 371 + 10*(r) + (371 + 10*(r)) = 738 + 20*(r) + 2 + 2 from LinNorm.sound [r] 1 (.add (.add (.lit 371) (.smul 10 (.var 0))) (.add (.lit 371) (.smul 10 (.var 0)))) (.add (.add (.add (.lit 738) (.smul 20 (.var 0))) (.lit 2)) (.lit 2)) rfl)
      (fun i h => odd_not_even (185 + 5 * r) i (by rw [← h]; exact (show 2*(185 + 5*(r)) + 1 = 371 + 10*(r) from LinNorm.sound [r] 1 (.add (.smul 2 (.add (.lit 185) (.smul 5 (.var 0)))) (.lit 1)) (.add (.lit 371) (.smul 10 (.var 0))) rfl))))
    (by rw [(show 738 + 20*(r) + 2 = 371 + 10*(r) + (369 + 10*(r)) from LinNorm.sound [r] 1 (.add (.add (.lit 738) (.smul 20 (.var 0))) (.lit 2)) (.add (.add (.lit 371) (.smul 10 (.var 0))) (.add (.lit 369) (.smul 10 (.var 0)))) rfl)]; exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (Nat.succ_pos 368) (Nat.le_add_right 369 _)))
    co_a9e co_a9e_ok.1 co_a9e_ok.2


def co_a9o : List Row := [((9,0), (163,10), (4,0)), ((67,4), (279,18), (33,2)), ((125,8), (105,6), (63,4)), ((183,12), (221,14), (92,6)), ((241,16), (47,2), (122,8)), ((190,10), (90,0), (96,5)), ((200,20), (110,20), (101,10))]

set_option maxRecDepth 20000 in
theorem co_a9o_ok : co_a9o.all (okRow 147 10 290 20) = true ∧ (splitsG co_a9o).all (chk2 290 20) = true := ⟨rfl, rfl⟩

theorem a9o (r : Nat) : indec (288 + 20 * r + 2) (co_a9o.map (evE r)) = true :=
  indec_two (288 + 20 * r) 147 10 290 20 r (show 290 + 20*(r) = 288 + 20*(r) + 2 from LinNorm.sound [r] 1 (.add (.lit 290) (.smul 20 (.var 0))) (.add (.add (.lit 288) (.smul 20 (.var 0))) (.lit 2)) rfl)
    (unit4 _ _ (show 147 + 10*(r) + (147 + 10*(r)) = 288 + 20*(r) + 2 + 4 from LinNorm.sound [r] 1 (.add (.add (.lit 147) (.smul 10 (.var 0))) (.add (.lit 147) (.smul 10 (.var 0)))) (.add (.add (.add (.lit 288) (.smul 20 (.var 0))) (.lit 2)) (.lit 4)) rfl)
      (fun i h => odd_not_even (73 + 5 * r) i (by rw [← h]; exact (show 2*(73 + 5*(r)) + 1 = 147 + 10*(r) from LinNorm.sound [r] 1 (.add (.smul 2 (.add (.lit 73) (.smul 5 (.var 0)))) (.lit 1)) (.add (.lit 147) (.smul 10 (.var 0))) rfl))))
    (by rw [(show 288 + 20*(r) + 2 = 147 + 10*(r) + (143 + 10*(r)) from LinNorm.sound [r] 1 (.add (.add (.lit 288) (.smul 20 (.var 0))) (.lit 2)) (.add (.add (.lit 147) (.smul 10 (.var 0))) (.add (.lit 143) (.smul 10 (.var 0)))) rfl)]; exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (Nat.succ_pos 142) (Nat.le_add_right 143 _)))
    co_a9o co_a9o_ok.1 co_a9o_ok.2

end APDoubleIrr5b

#print axioms APDoubleIrr5b.a3e
#print axioms APDoubleIrr5b.a3o
#print axioms APDoubleIrr5b.a7e
#print axioms APDoubleIrr5b.a7o
#print axioms APDoubleIrr5b.a9e
#print axioms APDoubleIrr5b.a9o
