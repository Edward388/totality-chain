/-
  T330 piece 2926. found/Pnp2926 -- cell 3, step C2e-5b: one level of the satF arithmetic, second half.
  Phase 3 (lv3, 123 -> 170): R (the remainder e) is copied onto 34 and 35, 34 turned over onto 36, the word g (later
  notL (H + 1)) taken from the list 31 onto 39, and the adder with carry-in true puts e + g + 1 onto 41 turned over.
  Phase 4 reads the top bit of 41. A zero (lv4k, 170 -> 231): the word M on the list is dropped and z' = e goes to 30.
  A one (lv4a, 170 -> 231): M is taken from the list and z' = e + M (the adder with carry-in false) goes to 30.
    * lv3, lv4k, lv4a.
  CIC dependence: none.
-/
import found.Pnp2925
namespace Found.Pnp2926
set_option autoImplicit false
open Found.Pnp20 (Ins upd nthI revApp upd_same upd_other)
open Found.Pnp2879 (RunsI runsI_seq run1I_jmp run1I_pop0 run1I_pop1 run1I_popE run1I_push)
open Found.Pnp2883 (runsI_fragI)
open Found.Pnp2872 (addBits addP)
open Found.Pnp2876 (encW wmvP)
open Found.Pnp2880 (wmv_run)
open Found.Pnp2881 (add_run)
open Found.Pnp2907 (clr_run)
open Found.Pnp2918 (mv1_run mv2_run)
open Found.Pnp2920 (rr0 lenR)
open Found.Pnp2925 (LV fW38 fA2 fW42a fW42b fA3)

/-- **Phase 3: copy e, take g, add with carry-in true onto 41.** -/
theorem lv3 (R g rest : List Bool) (hl : R.length = g.length) (x : Nat -> List Bool)
    (h21 : x 21 = R) (h34 : x 34 = []) (h35 : x 35 = []) (h36 : x 36 = []) (h31 : x 31 = encW g ++ rest)
    (h38 : x 38 = []) (h39 : x 39 = []) (h41 : x 41 = []) :
    Exists fun y : Nat -> List Bool =>
      RunsI LV ((4 * R.length + 1) + (3 * R.length + 1) + (4 * g.length + 2) + (3 * g.length + 1) + 1 +
        (4 * R.length + 1)) 123 x 170 y /\
      y 35 = revApp R [] /\ y 41 = revApp (addBits true R g) [] /\ y 31 = rest /\
      y 21 = [] /\ y 34 = [] /\ y 36 = [] /\ y 38 = [] /\ y 39 = [] /\
      (forall i, Nat.beq i 21 = false -> Nat.beq i 31 = false -> Nat.beq i 34 = false -> Nat.beq i 35 = false ->
        Nat.beq i 36 = false -> Nat.beq i 38 = false -> Nat.beq i 39 = false -> Nat.beq i 41 = false -> y i = x i) := by
  have ⟨y1, q1, a21, a34, a35, aO⟩ := mv2_run LV 123 21 34 35 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl R x h21
  rw [h34] at a34
  rw [h35] at a35
  have ⟨y2, q2, b34, b36, bO⟩ := mv1_run LV 130 34 36 rfl rfl rfl rfl rfl rfl _ y1 a34
  rw [aO 36 rfl rfl rfl, h36, rr0] at b36
  have ⟨y3, q3, c31, c38, cO⟩ := wmv_run 31 38 rfl g rest [] y2 ((bO 31 rfl rfl).trans ((aO 31 rfl rfl rfl).trans h31))
    ((bO 38 rfl rfl).trans ((aO 38 rfl rfl rfl).trans h38))
  have q3' := runsI_fragI LV 135 (wmvP 31 38) fW38 _ 0 7 y2 y3 q3
  have ⟨y4, q4, d38, d39, dO⟩ := mv1_run LV 142 38 39 rfl rfl rfl rfl rfl rfl _ y3 c38
  rw [cO 39 rfl rfl, bO 39 rfl rfl, aO 39 rfl rfl rfl, h39, rr0] at d39
  have q5 := run1I_jmp LV 147 159 rfl y4
  have e36 : y4 36 = R := (dO 36 rfl rfl).trans ((cO 36 rfl rfl).trans b36)
  have e41 : y4 41 = [] := (dO 41 rfl rfl).trans ((cO 41 rfl rfl).trans ((bO 41 rfl rfl).trans
    ((aO 41 rfl rfl rfl).trans h41)))
  have ⟨y6, q6, f41, f36, f39, fO⟩ := add_run 36 39 41 rfl rfl rfl R g true [] y4 hl e36 d39 e41
  have q6' := runsI_fragI LV 148 (addP 36 39 41) fA2 _ 11 22 y4 y6 q6
  have all := runsI_seq _ _ _ 123 159 170 x y4 y6 (runsI_seq _ _ 1 123 147 159 x y4 y4
    (runsI_seq _ _ _ 123 142 147 x y3 y4 (runsI_seq _ _ _ 123 135 142 x y2 y3
      (runsI_seq _ _ _ 123 130 135 x y1 y2 q1 q2) q3') q4) q5) q6'
  rw [lenR, lenR] at all
  refine ⟨y6, all, ?_, f41, ?_, ?_, ?_, f36, ?_, f39, ?_⟩
  · rw [fO 35 rfl rfl rfl, dO 35 rfl rfl, cO 35 rfl rfl, bO 35 rfl rfl]; exact a35
  · rw [fO 31 rfl rfl rfl, dO 31 rfl rfl]; exact c31
  · rw [fO 21 rfl rfl rfl, dO 21 rfl rfl, cO 21 rfl rfl, bO 21 rfl rfl]; exact a21
  · rw [fO 34 rfl rfl rfl, dO 34 rfl rfl, cO 34 rfl rfl]; exact b34
  · rw [fO 38 rfl rfl rfl]; exact d38
  · intro i i21 i31 i34 i35 i36 i38 i39 i41
    rw [fO i i36 i39 i41, dO i i38 i39, cO i i31 i38, bO i i34 i36, aO i i21 i34 i35]

/-- **Phase 4, top bit zero: z' = e.** -/
theorem lv4k (R L mW rest : List Bool) (x : Nat -> List Bool)
    (h41 : x 41 = false :: L) (h31 : x 31 = encW mW ++ rest) (h42 : x 42 = []) (h35 : x 35 = revApp R [])
    (h30 : x 30 = []) :
    Exists fun y : Nat -> List Bool =>
      RunsI LV (1 + (L.length + 1) + (4 * mW.length + 2) + (mW.length + 1) + (3 * R.length + 1) + 1) 170 x 231 y /\
      y 30 = R /\ y 31 = rest /\ y 35 = [] /\ y 41 = [] /\ y 42 = [] /\
      (forall i, Nat.beq i 30 = false -> Nat.beq i 31 = false -> Nat.beq i 35 = false -> Nat.beq i 41 = false ->
        Nat.beq i 42 = false -> y i = x i) := by
  have q1 := run1I_pop0 LV 170 41 171 171 186 rfl x L h41
  have ⟨y2, q2, b41, bO⟩ := clr_run LV 171 41 rfl L (upd x 41 L) (upd_same x 41 L)
  have o1 : forall i, Nat.beq i 41 = false -> upd x 41 L i = x i := fun i hi => upd_other x 41 i L hi
  have ⟨y3, q3, c31, c42, cO⟩ := wmv_run 31 42 rfl mW rest [] y2 ((bO 31 rfl).trans ((o1 31 rfl).trans h31))
    ((bO 42 rfl).trans ((o1 42 rfl).trans h42))
  have q3' := runsI_fragI LV 172 (wmvP 31 42) fW42a _ 0 7 y2 y3 q3
  have ⟨y4, q4, d42, dO⟩ := clr_run LV 179 42 rfl _ y3 c42
  have ⟨y5, q5, f35, f30, fO⟩ := mv1_run LV 180 35 30 rfl rfl rfl rfl rfl rfl _ y4
    ((dO 35 rfl).trans ((cO 35 rfl rfl).trans ((bO 35 rfl).trans ((o1 35 rfl).trans h35))))
  rw [dO 30 rfl, cO 30 rfl rfl, bO 30 rfl, o1 30 rfl, h30, rr0] at f30
  have q6 := run1I_jmp LV 185 231 rfl y5
  have all := runsI_seq _ _ 1 170 185 231 x y5 y5 (runsI_seq _ _ _ 170 180 185 x y4 y5
    (runsI_seq _ _ _ 170 179 180 x y3 y4 (runsI_seq _ _ _ 170 172 179 x y2 y3
      (runsI_seq _ 1 _ 170 171 172 x _ y2 q1 q2) q3') q4) q5) q6
  rw [lenR, lenR] at all
  refine ⟨y5, all, f30, ?_, f35, ?_, ?_, ?_⟩
  · rw [fO 31 rfl rfl, dO 31 rfl]; exact c31
  · rw [fO 41 rfl rfl, dO 41 rfl, cO 41 rfl rfl]; exact b41
  · rw [fO 42 rfl rfl]; exact d42
  · intro i i30 i31 i35 i41 i42
    rw [fO i i35 i30, dO i i42, cO i i31 i42, bO i i41, o1 i i41]

/-- **Phase 4, top bit one: z' = e + M.** -/
theorem lv4a (R L mW rest : List Bool) (hl : R.length = mW.length) (x : Nat -> List Bool)
    (h41 : x 41 = true :: L) (h31 : x 31 = encW mW ++ rest) (h42 : x 42 = []) (h43 : x 43 = []) (h44 : x 44 = [])
    (h45 : x 45 = []) (h35 : x 35 = revApp R []) (h30 : x 30 = []) :
    Exists fun y : Nat -> List Bool =>
      RunsI LV (1 + (L.length + 1) + (4 * mW.length + 2) + (3 * mW.length + 1) + (3 * R.length + 1) +
        (4 * R.length + 1) + (3 * R.length + 1)) 170 x 231 y /\
      y 30 = addBits false R mW /\ y 31 = rest /\ y 35 = [] /\ y 41 = [] /\ y 42 = [] /\ y 43 = [] /\
      y 44 = [] /\ y 45 = [] /\
      (forall i, Nat.beq i 30 = false -> Nat.beq i 31 = false -> Nat.beq i 35 = false -> Nat.beq i 41 = false ->
        Nat.beq i 42 = false -> Nat.beq i 43 = false -> Nat.beq i 44 = false -> Nat.beq i 45 = false ->
        y i = x i) := by
  have q1 := run1I_pop1 LV 170 41 171 171 186 rfl x L h41
  have ⟨y2, q2, b41, bO⟩ := clr_run LV 186 41 rfl L (upd x 41 L) (upd_same x 41 L)
  have o1 : forall i, Nat.beq i 41 = false -> upd x 41 L i = x i := fun i hi => upd_other x 41 i L hi
  have ⟨y3, q3, c31, c42, cO⟩ := wmv_run 31 42 rfl mW rest [] y2 ((bO 31 rfl).trans ((o1 31 rfl).trans h31))
    ((bO 42 rfl).trans ((o1 42 rfl).trans h42))
  have q3' := runsI_fragI LV 187 (wmvP 31 42) fW42b _ 0 7 y2 y3 q3
  have ⟨y4, q4, d42, d43, dO⟩ := mv1_run LV 194 42 43 rfl rfl rfl rfl rfl rfl _ y3 c42
  rw [cO 43 rfl rfl, bO 43 rfl, o1 43 rfl, h43, rr0] at d43
  have ⟨y5, q5, f35, f44, fO⟩ := mv1_run LV 199 35 44 rfl rfl rfl rfl rfl rfl _ y4
    ((dO 35 rfl rfl).trans ((cO 35 rfl rfl).trans ((bO 35 rfl).trans ((o1 35 rfl).trans h35))))
  rw [dO 44 rfl rfl, cO 44 rfl rfl, bO 44 rfl, o1 44 rfl, h44, rr0] at f44
  have e45 : y5 45 = [] := (fO 45 rfl rfl).trans ((dO 45 rfl rfl).trans ((cO 45 rfl rfl).trans
    ((bO 45 rfl).trans ((o1 45 rfl).trans h45))))
  have e43 : y5 43 = mW := (fO 43 rfl rfl).trans d43
  have ⟨y6, q6, g45, g44, g43, gO⟩ := add_run 44 43 45 rfl rfl rfl R mW false [] y5 hl f44 e43 e45
  have q6' := runsI_fragI LV 204 (addP 44 43 45) fA3 _ 0 22 y5 y6 q6
  have ⟨y7, q7, h45', h30', hO⟩ := mv1_run LV 226 45 30 rfl rfl rfl rfl rfl rfl _ y6 g45
  rw [gO 30 rfl rfl rfl, fO 30 rfl rfl, dO 30 rfl rfl, cO 30 rfl rfl, bO 30 rfl, o1 30 rfl, h30, rr0] at h30'
  have all := runsI_seq _ _ _ 170 226 231 x y6 y7 (runsI_seq _ _ _ 170 204 226 x y5 y6
    (runsI_seq _ _ _ 170 199 204 x y4 y5 (runsI_seq _ _ _ 170 194 199 x y3 y4
      (runsI_seq _ _ _ 170 187 194 x y2 y3 (runsI_seq _ 1 _ 170 186 187 x _ y2 q1 q2) q3') q4) q5) q6') q7
  rw [lenR, lenR, lenR, Found.Pnp2917.len_add false R mW hl] at all
  refine ⟨y7, all, h30', ?_, ?_, ?_, ?_, ?_, ?_, h45', ?_⟩
  · rw [hO 31 rfl rfl, gO 31 rfl rfl rfl, fO 31 rfl rfl, dO 31 rfl rfl]; exact c31
  · rw [hO 35 rfl rfl, gO 35 rfl rfl rfl]; exact f35
  · rw [hO 41 rfl rfl, gO 41 rfl rfl rfl, fO 41 rfl rfl, dO 41 rfl rfl, cO 41 rfl rfl]; exact b41
  · rw [hO 42 rfl rfl, gO 42 rfl rfl rfl, fO 42 rfl rfl]; exact d42
  · rw [hO 43 rfl rfl]; exact g43
  · rw [hO 44 rfl rfl]; exact g44
  · intro i i30 i31 i35 i41 i42 i43 i44 i45
    rw [hO i i45 i30, gO i i44 i43 i45, fO i i35 i44, dO i i42 i43, cO i i31 i42, bO i i41, o1 i i41]

end Found.Pnp2926

#print axioms Found.Pnp2926.lv3
#print axioms Found.Pnp2926.lv4k
#print axioms Found.Pnp2926.lv4a
