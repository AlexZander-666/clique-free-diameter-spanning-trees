import Labels32
open Count25 Count25.TreeDP Count25.Local Count25.Cover SimpleGraph Trees32
namespace G32Cover
set_option maxHeartbeats 6000000
set_option maxRecDepth 6000

-- B12.lean, upper_12_4. The original constraint splits and contradictions follow.
theorem lift_12_4 (G : SimpleGraph (Fin 3)) (h : Layered G 0 l12) :
    ∃ E ∈ entries rows_12_4, G ≤ graph E :=
  let R := ∃ E ∈ entries rows_12_4, G ≤ graph E
  have hu := band_12 G h
  have win0 : R :=
    ⟨g000, List.mem_of_getElem? (i := 0) rfl, mask hu g000 [] rfl trivial⟩
  win0

-- B131.lean, upper_131_4. The original constraint splits and contradictions follow.
theorem lift_131_4 (G : SimpleGraph (Fin 5)) (h : Layered G 0 l131) (hf : G.CliqueFree 4) :
    ∃ E ∈ entries rows_131_4, G ≤ graph E :=
  let R := ∃ E ∈ entries rows_131_4, G ≤ graph E
  have hu := band_131 G h
  have bad0 (m0 : ¬G.Adj 0 1) : R :=
    (noPrev h 1 (of_decide_eq_true rfl) [(0,1)]
      (of_decide_eq_true rfl) ⟨m0,trivial⟩).elim
  have bad1 (m1 : ¬G.Adj 0 2) : R :=
    (noPrev h 2 (of_decide_eq_true rfl) [(0,2)]
      (of_decide_eq_true rfl) ⟨m1,trivial⟩).elim
  have bad2 (m2 : ¬G.Adj 0 3) : R :=
    (noPrev h 3 (of_decide_eq_true rfl) [(0,3)]
      (of_decide_eq_true rfl) ⟨m2,trivial⟩).elim
  have win19 (m6 : ¬G.Adj 2 3) : R :=
    ⟨g019, List.mem_of_getElem? (i := 0) rfl, mask hu g019 [(2,3)] rfl ⟨m6,trivial⟩⟩
  have win20 (m4 : ¬G.Adj 1 3) : R :=
    ⟨g020, List.mem_of_getElem? (i := 1) rfl, mask hu g020 [(1,3)] rfl ⟨m4,trivial⟩⟩
  have win21 (m3 : ¬G.Adj 1 2) : R :=
    ⟨g021, List.mem_of_getElem? (i := 2) rfl, mask hu g021 [(1,2)] rfl ⟨m3,trivial⟩⟩
  have fork0
      (c0 : (¬G.Adj 0 1) → R)
      (c1 : (¬G.Adj 0 2) → R)
      (c2 : (¬G.Adj 0 3) → R)
      (c3 : (¬G.Adj 1 2) → R)
      (c4 : (¬G.Adj 1 3) → R)
      (c6 : (¬G.Adj 2 3) → R)
      : R :=
    Classical.byContradiction fun no ↦
      notComplete hf [0, 1, 2, 3] rfl
        ⟨⟨Classical.byContradiction (fun m ↦ no (c0 m)),
         Classical.byContradiction (fun m ↦ no (c1 m)),
         Classical.byContradiction (fun m ↦ no (c2 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c3 m)),
         Classical.byContradiction (fun m ↦ no (c4 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c6 m)),
         trivial⟩,
         trivial,
         trivial⟩
  have split0 : R :=
    fork0
      (fun m0 ↦ bad0 m0)
      (fun m1 ↦ bad1 m1)
      (fun m2 ↦ bad2 m2)
      (fun m3 ↦ win21 m3)
      (fun m4 ↦ win20 m4)
      (fun m6 ↦ win19 m6)
  split0

-- B131.lean, upper_131_5. The original constraint splits and contradictions follow.
theorem lift_131_5 (G : SimpleGraph (Fin 5)) (h : Layered G 0 l131) :
    ∃ E ∈ entries rows_131_5, G ≤ graph E :=
  let R := ∃ E ∈ entries rows_131_5, G ≤ graph E
  have hu := band_131 G h
  have win29 : R :=
    ⟨g029, List.mem_of_getElem? (i := 0) rfl, mask hu g029 [] rfl trivial⟩
  win29

-- B121.lean, upper_121_4. The original constraint splits and contradictions follow.
theorem lift_121_4 (G : SimpleGraph (Fin 4)) (h : Layered G 0 l121) :
    ∃ E ∈ entries rows_121_4, G ≤ graph E :=
  let R := ∃ E ∈ entries rows_121_4, G ≤ graph E
  have hu := band_121 G h
  have win4 : R :=
    ⟨g004, List.mem_of_getElem? (i := 0) rfl, mask hu g004 [] rfl trivial⟩
  win4

-- B122.lean, upper_122_4. The original constraint splits and contradictions follow.
theorem lift_122_4 (G : SimpleGraph (Fin 5)) (h : Layered G 0 l122) (hf : G.CliqueFree 4) :
    ∃ E ∈ entries rows_122_4, G ≤ graph E :=
  let R := ∃ E ∈ entries rows_122_4, G ≤ graph E
  have hu := band_122 G h
  have win10 (m7 : ¬G.Adj 3 4) : R :=
    ⟨g010, List.mem_of_getElem? (i := 0) rfl, mask hu g010 [(3,4)] rfl ⟨m7,trivial⟩⟩
  have win11 (m6 : ¬G.Adj 2 4) : R :=
    ⟨g011, List.mem_of_getElem? (i := 1) rfl, mask hu g011 [(2,4)] rfl ⟨m6,trivial⟩⟩
  have win12 (m5 : ¬G.Adj 2 3) : R :=
    ⟨g012, List.mem_of_getElem? (i := 2) rfl, mask hu g012 [(2,3)] rfl ⟨m5,trivial⟩⟩
  have win13 (m4 : ¬G.Adj 1 4) : R :=
    ⟨g013, List.mem_of_getElem? (i := 3) rfl, mask hu g013 [(1,4)] rfl ⟨m4,trivial⟩⟩
  have win14 (m3 : ¬G.Adj 1 3) : R :=
    ⟨g014, List.mem_of_getElem? (i := 4) rfl, mask hu g014 [(1,3)] rfl ⟨m3,trivial⟩⟩
  have win15 (m2 : ¬G.Adj 1 2) : R :=
    ⟨g015, List.mem_of_getElem? (i := 5) rfl, mask hu g015 [(1,2)] rfl ⟨m2,trivial⟩⟩
  have fork0
      (c2 : (¬G.Adj 1 2) → R)
      (c3 : (¬G.Adj 1 3) → R)
      (c4 : (¬G.Adj 1 4) → R)
      (c5 : (¬G.Adj 2 3) → R)
      (c6 : (¬G.Adj 2 4) → R)
      (c7 : (¬G.Adj 3 4) → R)
      : R :=
    Classical.byContradiction fun no ↦
      notComplete hf [1, 2, 3, 4] rfl
        ⟨⟨Classical.byContradiction (fun m ↦ no (c2 m)),
         Classical.byContradiction (fun m ↦ no (c3 m)),
         Classical.byContradiction (fun m ↦ no (c4 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c5 m)),
         Classical.byContradiction (fun m ↦ no (c6 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c7 m)),
         trivial⟩,
         trivial,
         trivial⟩
  have split0 : R :=
    fork0
      (fun m2 ↦ win15 m2)
      (fun m3 ↦ win14 m3)
      (fun m4 ↦ win13 m4)
      (fun m5 ↦ win12 m5)
      (fun m6 ↦ win11 m6)
      (fun m7 ↦ win10 m7)
  split0

-- B122.lean, upper_122_5. The original constraint splits and contradictions follow.
theorem lift_122_5 (G : SimpleGraph (Fin 5)) (h : Layered G 0 l122) :
    ∃ E ∈ entries rows_122_5, G ≤ graph E :=
  let R := ∃ E ∈ entries rows_122_5, G ≤ graph E
  have hu := band_122 G h
  have win22 : R :=
    ⟨g022, List.mem_of_getElem? (i := 0) rfl, mask hu g022 [] rfl trivial⟩
  win22

-- B13.lean, upper_13_4. The original constraint splits and contradictions follow.
theorem lift_13_4 (G : SimpleGraph (Fin 4)) (h : Layered G 0 l13) (hf : G.CliqueFree 4) :
    ∃ E ∈ entries rows_13_4, G ≤ graph E :=
  let R := ∃ E ∈ entries rows_13_4, G ≤ graph E
  have hu := band_13 G h
  have bad0 (m0 : ¬G.Adj 0 1) : R :=
    (noPrev h 1 (of_decide_eq_true rfl) [(0,1)]
      (of_decide_eq_true rfl) ⟨m0,trivial⟩).elim
  have bad1 (m1 : ¬G.Adj 0 2) : R :=
    (noPrev h 2 (of_decide_eq_true rfl) [(0,2)]
      (of_decide_eq_true rfl) ⟨m1,trivial⟩).elim
  have bad2 (m2 : ¬G.Adj 0 3) : R :=
    (noPrev h 3 (of_decide_eq_true rfl) [(0,3)]
      (of_decide_eq_true rfl) ⟨m2,trivial⟩).elim
  have win1 (m5 : ¬G.Adj 2 3) : R :=
    ⟨g001, List.mem_of_getElem? (i := 0) rfl, mask hu g001 [(2,3)] rfl ⟨m5,trivial⟩⟩
  have win2 (m4 : ¬G.Adj 1 3) : R :=
    ⟨g002, List.mem_of_getElem? (i := 1) rfl, mask hu g002 [(1,3)] rfl ⟨m4,trivial⟩⟩
  have win3 (m3 : ¬G.Adj 1 2) : R :=
    ⟨g003, List.mem_of_getElem? (i := 2) rfl, mask hu g003 [(1,2)] rfl ⟨m3,trivial⟩⟩
  have fork0
      (c0 : (¬G.Adj 0 1) → R)
      (c1 : (¬G.Adj 0 2) → R)
      (c2 : (¬G.Adj 0 3) → R)
      (c3 : (¬G.Adj 1 2) → R)
      (c4 : (¬G.Adj 1 3) → R)
      (c5 : (¬G.Adj 2 3) → R)
      : R :=
    Classical.byContradiction fun no ↦
      notComplete hf [0, 1, 2, 3] rfl
        ⟨⟨Classical.byContradiction (fun m ↦ no (c0 m)),
         Classical.byContradiction (fun m ↦ no (c1 m)),
         Classical.byContradiction (fun m ↦ no (c2 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c3 m)),
         Classical.byContradiction (fun m ↦ no (c4 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c5 m)),
         trivial⟩,
         trivial,
         trivial⟩
  have split0 : R :=
    fork0
      (fun m0 ↦ bad0 m0)
      (fun m1 ↦ bad1 m1)
      (fun m2 ↦ bad2 m2)
      (fun m3 ↦ win3 m3)
      (fun m4 ↦ win2 m4)
      (fun m5 ↦ win1 m5)
  split0

-- B13.lean, upper_13_5. The original constraint splits and contradictions follow.
theorem lift_13_5 (G : SimpleGraph (Fin 4)) (h : Layered G 0 l13) :
    ∃ E ∈ entries rows_13_5, G ≤ graph E :=
  let R := ∃ E ∈ entries rows_13_5, G ≤ graph E
  have hu := band_13 G h
  have win5 : R :=
    ⟨g005, List.mem_of_getElem? (i := 0) rfl, mask hu g005 [] rfl trivial⟩
  win5

-- B1221.lean, upper_1221_4. The original constraint splits and contradictions follow.
theorem lift_1221_4 (G : SimpleGraph (Fin 6)) (h : Layered G 0 l1221) (hf : G.CliqueFree 4) :
    ∃ E ∈ entries rows_1221_4, G ≤ graph E :=
  let R := ∃ E ∈ entries rows_1221_4, G ≤ graph E
  have hu := band_1221 G h
  have win34 (m7 : ¬G.Adj 3 4) : R :=
    ⟨g034, List.mem_of_getElem? (i := 0) rfl, mask hu g034 [(3,4)] rfl ⟨m7,trivial⟩⟩
  have win35 (m6 : ¬G.Adj 2 4) : R :=
    ⟨g035, List.mem_of_getElem? (i := 1) rfl, mask hu g035 [(2,4)] rfl ⟨m6,trivial⟩⟩
  have win36 (m5 : ¬G.Adj 2 3) : R :=
    ⟨g036, List.mem_of_getElem? (i := 2) rfl, mask hu g036 [(2,3)] rfl ⟨m5,trivial⟩⟩
  have win38 (m4 : ¬G.Adj 1 4) : R :=
    ⟨g038, List.mem_of_getElem? (i := 3) rfl, mask hu g038 [(1,4)] rfl ⟨m4,trivial⟩⟩
  have win40 (m3 : ¬G.Adj 1 3) : R :=
    ⟨g040, List.mem_of_getElem? (i := 4) rfl, mask hu g040 [(1,3)] rfl ⟨m3,trivial⟩⟩
  have win42 (m2 : ¬G.Adj 1 2) : R :=
    ⟨g042, List.mem_of_getElem? (i := 5) rfl, mask hu g042 [(1,2)] rfl ⟨m2,trivial⟩⟩
  have fork0
      (c2 : (¬G.Adj 1 2) → R)
      (c3 : (¬G.Adj 1 3) → R)
      (c4 : (¬G.Adj 1 4) → R)
      (c5 : (¬G.Adj 2 3) → R)
      (c6 : (¬G.Adj 2 4) → R)
      (c7 : (¬G.Adj 3 4) → R)
      : R :=
    Classical.byContradiction fun no ↦
      notComplete hf [1, 2, 3, 4] rfl
        ⟨⟨Classical.byContradiction (fun m ↦ no (c2 m)),
         Classical.byContradiction (fun m ↦ no (c3 m)),
         Classical.byContradiction (fun m ↦ no (c4 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c5 m)),
         Classical.byContradiction (fun m ↦ no (c6 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c7 m)),
         trivial⟩,
         trivial,
         trivial⟩
  have split0 : R :=
    fork0
      (fun m2 ↦ win42 m2)
      (fun m3 ↦ win40 m3)
      (fun m4 ↦ win38 m4)
      (fun m5 ↦ win36 m5)
      (fun m6 ↦ win35 m6)
      (fun m7 ↦ win34 m7)
  split0

-- B1221.lean, upper_1221_5. The original constraint splits and contradictions follow.
theorem lift_1221_5 (G : SimpleGraph (Fin 6)) (h : Layered G 0 l1221) :
    ∃ E ∈ entries rows_1221_5, G ≤ graph E :=
  let R := ∃ E ∈ entries rows_1221_5, G ≤ graph E
  have hu := band_1221 G h
  have win61 : R :=
    ⟨g061, List.mem_of_getElem? (i := 0) rfl, mask hu g061 [] rfl trivial⟩
  win61

-- B14.lean, upper_14_4. The original constraint splits and contradictions follow.
theorem lift_14_4 (G : SimpleGraph (Fin 5)) (h : Layered G 0 l14) (hf : G.CliqueFree 4) :
    ∃ E ∈ entries rows_14_4, G ≤ graph E :=
  let R := ∃ E ∈ entries rows_14_4, G ≤ graph E
  have hu := band_14 G h
  have bad0 (m0 : ¬G.Adj 0 1) : R :=
    (noPrev h 1 (of_decide_eq_true rfl) [(0,1)]
      (of_decide_eq_true rfl) ⟨m0,trivial⟩).elim
  have bad1 (m1 : ¬G.Adj 0 2) : R :=
    (noPrev h 2 (of_decide_eq_true rfl) [(0,2)]
      (of_decide_eq_true rfl) ⟨m1,trivial⟩).elim
  have bad2 (m2 : ¬G.Adj 0 3) : R :=
    (noPrev h 3 (of_decide_eq_true rfl) [(0,3)]
      (of_decide_eq_true rfl) ⟨m2,trivial⟩).elim
  have bad3 (m3 : ¬G.Adj 0 4) : R :=
    (noPrev h 4 (of_decide_eq_true rfl) [(0,4)]
      (of_decide_eq_true rfl) ⟨m3,trivial⟩).elim
  have win6 (m7 : ¬G.Adj 2 3) (m8 : ¬G.Adj 2 4) (m9 : ¬G.Adj 3 4) : R :=
    ⟨g006, List.mem_of_getElem? (i := 0) rfl, mask hu g006 [(2,3),(2,4),(3,4)] rfl ⟨m7,m8,m9,trivial⟩⟩
  have win7 (m5 : ¬G.Adj 1 3) (m6 : ¬G.Adj 1 4) (m9 : ¬G.Adj 3 4) : R :=
    ⟨g007, List.mem_of_getElem? (i := 1) rfl, mask hu g007 [(1,3),(1,4),(3,4)] rfl ⟨m5,m6,m9,trivial⟩⟩
  have win8 (m4 : ¬G.Adj 1 2) (m6 : ¬G.Adj 1 4) (m8 : ¬G.Adj 2 4) : R :=
    ⟨g008, List.mem_of_getElem? (i := 2) rfl, mask hu g008 [(1,2),(1,4),(2,4)] rfl ⟨m4,m6,m8,trivial⟩⟩
  have win9 (m4 : ¬G.Adj 1 2) (m5 : ¬G.Adj 1 3) (m7 : ¬G.Adj 2 3) : R :=
    ⟨g009, List.mem_of_getElem? (i := 3) rfl, mask hu g009 [(1,2),(1,3),(2,3)] rfl ⟨m4,m5,m7,trivial⟩⟩
  have win16 (m6 : ¬G.Adj 1 4) (m7 : ¬G.Adj 2 3) : R :=
    ⟨g016, List.mem_of_getElem? (i := 4) rfl, mask hu g016 [(1,4),(2,3)] rfl ⟨m6,m7,trivial⟩⟩
  have win17 (m5 : ¬G.Adj 1 3) (m8 : ¬G.Adj 2 4) : R :=
    ⟨g017, List.mem_of_getElem? (i := 5) rfl, mask hu g017 [(1,3),(2,4)] rfl ⟨m5,m8,trivial⟩⟩
  have win18 (m4 : ¬G.Adj 1 2) (m9 : ¬G.Adj 3 4) : R :=
    ⟨g018, List.mem_of_getElem? (i := 6) rfl, mask hu g018 [(1,2),(3,4)] rfl ⟨m4,m9,trivial⟩⟩
  have fork3
      (c1 : (¬G.Adj 0 2) → R)
      (c2 : (¬G.Adj 0 3) → R)
      (c3 : (¬G.Adj 0 4) → R)
      (c7 : (¬G.Adj 2 3) → R)
      (c8 : (¬G.Adj 2 4) → R)
      (c9 : (¬G.Adj 3 4) → R)
      : R :=
    Classical.byContradiction fun no ↦
      notComplete hf [0, 2, 3, 4] rfl
        ⟨⟨Classical.byContradiction (fun m ↦ no (c1 m)),
         Classical.byContradiction (fun m ↦ no (c2 m)),
         Classical.byContradiction (fun m ↦ no (c3 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c7 m)),
         Classical.byContradiction (fun m ↦ no (c8 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c9 m)),
         trivial⟩,
         trivial,
         trivial⟩
  have split0 (m4 : ¬G.Adj 1 2) (m5 : ¬G.Adj 1 3) : R :=
    fork3
      (fun m1 ↦ bad1 m1)
      (fun m2 ↦ bad2 m2)
      (fun m3 ↦ bad3 m3)
      (fun m7 ↦ win9 m4 m5 m7)
      (fun m8 ↦ win17 m5 m8)
      (fun m9 ↦ win18 m4 m9)
  have split1 (m4 : ¬G.Adj 1 2) (m6 : ¬G.Adj 1 4) : R :=
    fork3
      (fun m1 ↦ bad1 m1)
      (fun m2 ↦ bad2 m2)
      (fun m3 ↦ bad3 m3)
      (fun m7 ↦ win16 m6 m7)
      (fun m8 ↦ win8 m4 m6 m8)
      (fun m9 ↦ win18 m4 m9)
  have fork2
      (c0 : (¬G.Adj 0 1) → R)
      (c2 : (¬G.Adj 0 3) → R)
      (c3 : (¬G.Adj 0 4) → R)
      (c5 : (¬G.Adj 1 3) → R)
      (c6 : (¬G.Adj 1 4) → R)
      (c9 : (¬G.Adj 3 4) → R)
      : R :=
    Classical.byContradiction fun no ↦
      notComplete hf [0, 1, 3, 4] rfl
        ⟨⟨Classical.byContradiction (fun m ↦ no (c0 m)),
         Classical.byContradiction (fun m ↦ no (c2 m)),
         Classical.byContradiction (fun m ↦ no (c3 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c5 m)),
         Classical.byContradiction (fun m ↦ no (c6 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c9 m)),
         trivial⟩,
         trivial,
         trivial⟩
  have split2 (m4 : ¬G.Adj 1 2) : R :=
    fork2
      (fun m0 ↦ bad0 m0)
      (fun m2 ↦ bad2 m2)
      (fun m3 ↦ bad3 m3)
      (fun m5 ↦ split0 m4 m5)
      (fun m6 ↦ split1 m4 m6)
      (fun m9 ↦ win18 m4 m9)
  have split3 (m5 : ¬G.Adj 1 3) (m6 : ¬G.Adj 1 4) : R :=
    fork3
      (fun m1 ↦ bad1 m1)
      (fun m2 ↦ bad2 m2)
      (fun m3 ↦ bad3 m3)
      (fun m7 ↦ win16 m6 m7)
      (fun m8 ↦ win17 m5 m8)
      (fun m9 ↦ win7 m5 m6 m9)
  have fork1
      (c0 : (¬G.Adj 0 1) → R)
      (c1 : (¬G.Adj 0 2) → R)
      (c3 : (¬G.Adj 0 4) → R)
      (c4 : (¬G.Adj 1 2) → R)
      (c6 : (¬G.Adj 1 4) → R)
      (c8 : (¬G.Adj 2 4) → R)
      : R :=
    Classical.byContradiction fun no ↦
      notComplete hf [0, 1, 2, 4] rfl
        ⟨⟨Classical.byContradiction (fun m ↦ no (c0 m)),
         Classical.byContradiction (fun m ↦ no (c1 m)),
         Classical.byContradiction (fun m ↦ no (c3 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c4 m)),
         Classical.byContradiction (fun m ↦ no (c6 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c8 m)),
         trivial⟩,
         trivial,
         trivial⟩
  have split4 (m5 : ¬G.Adj 1 3) : R :=
    fork1
      (fun m0 ↦ bad0 m0)
      (fun m1 ↦ bad1 m1)
      (fun m3 ↦ bad3 m3)
      (fun m4 ↦ split0 m4 m5)
      (fun m6 ↦ split3 m5 m6)
      (fun m8 ↦ win17 m5 m8)
  have split5 (m4 : ¬G.Adj 1 2) (m7 : ¬G.Adj 2 3) : R :=
    fork2
      (fun m0 ↦ bad0 m0)
      (fun m2 ↦ bad2 m2)
      (fun m3 ↦ bad3 m3)
      (fun m5 ↦ win9 m4 m5 m7)
      (fun m6 ↦ win16 m6 m7)
      (fun m9 ↦ win18 m4 m9)
  have split6 (m7 : ¬G.Adj 2 3) (m8 : ¬G.Adj 2 4) : R :=
    fork2
      (fun m0 ↦ bad0 m0)
      (fun m2 ↦ bad2 m2)
      (fun m3 ↦ bad3 m3)
      (fun m5 ↦ win17 m5 m8)
      (fun m6 ↦ win16 m6 m7)
      (fun m9 ↦ win6 m7 m8 m9)
  have split7 (m7 : ¬G.Adj 2 3) : R :=
    fork1
      (fun m0 ↦ bad0 m0)
      (fun m1 ↦ bad1 m1)
      (fun m3 ↦ bad3 m3)
      (fun m4 ↦ split5 m4 m7)
      (fun m6 ↦ win16 m6 m7)
      (fun m8 ↦ split6 m7 m8)
  have fork0
      (c0 : (¬G.Adj 0 1) → R)
      (c1 : (¬G.Adj 0 2) → R)
      (c2 : (¬G.Adj 0 3) → R)
      (c4 : (¬G.Adj 1 2) → R)
      (c5 : (¬G.Adj 1 3) → R)
      (c7 : (¬G.Adj 2 3) → R)
      : R :=
    Classical.byContradiction fun no ↦
      notComplete hf [0, 1, 2, 3] rfl
        ⟨⟨Classical.byContradiction (fun m ↦ no (c0 m)),
         Classical.byContradiction (fun m ↦ no (c1 m)),
         Classical.byContradiction (fun m ↦ no (c2 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c4 m)),
         Classical.byContradiction (fun m ↦ no (c5 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c7 m)),
         trivial⟩,
         trivial,
         trivial⟩
  have split8 : R :=
    fork0
      (fun m0 ↦ bad0 m0)
      (fun m1 ↦ bad1 m1)
      (fun m2 ↦ bad2 m2)
      (fun m4 ↦ split2 m4)
      (fun m5 ↦ split4 m5)
      (fun m7 ↦ split7 m7)
  split8

-- B14.lean, upper_14_5. The original constraint splits and contradictions follow.
theorem lift_14_5 (G : SimpleGraph (Fin 5)) (h : Layered G 0 l14) (hf : G.CliqueFree 5) :
    ∃ E ∈ entries rows_14_5, G ≤ graph E :=
  let R := ∃ E ∈ entries rows_14_5, G ≤ graph E
  have hu := band_14 G h
  have bad0 (m0 : ¬G.Adj 0 1) : R :=
    (noPrev h 1 (of_decide_eq_true rfl) [(0,1)]
      (of_decide_eq_true rfl) ⟨m0,trivial⟩).elim
  have bad1 (m1 : ¬G.Adj 0 2) : R :=
    (noPrev h 2 (of_decide_eq_true rfl) [(0,2)]
      (of_decide_eq_true rfl) ⟨m1,trivial⟩).elim
  have bad2 (m2 : ¬G.Adj 0 3) : R :=
    (noPrev h 3 (of_decide_eq_true rfl) [(0,3)]
      (of_decide_eq_true rfl) ⟨m2,trivial⟩).elim
  have bad3 (m3 : ¬G.Adj 0 4) : R :=
    (noPrev h 4 (of_decide_eq_true rfl) [(0,4)]
      (of_decide_eq_true rfl) ⟨m3,trivial⟩).elim
  have win23 (m9 : ¬G.Adj 3 4) : R :=
    ⟨g023, List.mem_of_getElem? (i := 0) rfl, mask hu g023 [(3,4)] rfl ⟨m9,trivial⟩⟩
  have win24 (m8 : ¬G.Adj 2 4) : R :=
    ⟨g024, List.mem_of_getElem? (i := 1) rfl, mask hu g024 [(2,4)] rfl ⟨m8,trivial⟩⟩
  have win25 (m7 : ¬G.Adj 2 3) : R :=
    ⟨g025, List.mem_of_getElem? (i := 2) rfl, mask hu g025 [(2,3)] rfl ⟨m7,trivial⟩⟩
  have win26 (m6 : ¬G.Adj 1 4) : R :=
    ⟨g026, List.mem_of_getElem? (i := 3) rfl, mask hu g026 [(1,4)] rfl ⟨m6,trivial⟩⟩
  have win27 (m5 : ¬G.Adj 1 3) : R :=
    ⟨g027, List.mem_of_getElem? (i := 4) rfl, mask hu g027 [(1,3)] rfl ⟨m5,trivial⟩⟩
  have win28 (m4 : ¬G.Adj 1 2) : R :=
    ⟨g028, List.mem_of_getElem? (i := 5) rfl, mask hu g028 [(1,2)] rfl ⟨m4,trivial⟩⟩
  have fork0
      (c0 : (¬G.Adj 0 1) → R)
      (c1 : (¬G.Adj 0 2) → R)
      (c2 : (¬G.Adj 0 3) → R)
      (c3 : (¬G.Adj 0 4) → R)
      (c4 : (¬G.Adj 1 2) → R)
      (c5 : (¬G.Adj 1 3) → R)
      (c6 : (¬G.Adj 1 4) → R)
      (c7 : (¬G.Adj 2 3) → R)
      (c8 : (¬G.Adj 2 4) → R)
      (c9 : (¬G.Adj 3 4) → R)
      : R :=
    Classical.byContradiction fun no ↦
      notComplete hf [0, 1, 2, 3, 4] rfl
        ⟨⟨Classical.byContradiction (fun m ↦ no (c0 m)),
         Classical.byContradiction (fun m ↦ no (c1 m)),
         Classical.byContradiction (fun m ↦ no (c2 m)),
         Classical.byContradiction (fun m ↦ no (c3 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c4 m)),
         Classical.byContradiction (fun m ↦ no (c5 m)),
         Classical.byContradiction (fun m ↦ no (c6 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c7 m)),
         Classical.byContradiction (fun m ↦ no (c8 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c9 m)),
         trivial⟩,
         trivial,
         trivial⟩
  have split0 : R :=
    fork0
      (fun m0 ↦ bad0 m0)
      (fun m1 ↦ bad1 m1)
      (fun m2 ↦ bad2 m2)
      (fun m3 ↦ bad3 m3)
      (fun m4 ↦ win28 m4)
      (fun m5 ↦ win27 m5)
      (fun m6 ↦ win26 m6)
      (fun m7 ↦ win25 m7)
      (fun m8 ↦ win24 m8)
      (fun m9 ↦ win23 m9)
  split0

-- B14.lean, upper_14_6. The original constraint splits and contradictions follow.
theorem lift_14_6 (G : SimpleGraph (Fin 5)) (h : Layered G 0 l14) :
    ∃ E ∈ entries rows_14_6, G ≤ graph E :=
  let R := ∃ E ∈ entries rows_14_6, G ≤ graph E
  have hu := band_14 G h
  have win43 : R :=
    ⟨g043, List.mem_of_getElem? (i := 0) rfl, mask hu g043 [] rfl trivial⟩
  win43

-- B141.lean, upper_141_4. The original constraint splits and contradictions follow.
theorem lift_141_4 (G : SimpleGraph (Fin 6)) (h : Layered G 0 l141) (hf : G.CliqueFree 4) :
    ∃ E ∈ entries rows_141_4, G ≤ graph E :=
  let R := ∃ E ∈ entries rows_141_4, G ≤ graph E
  have hu := band_141 G h
  have bad0 (m0 : ¬G.Adj 0 1) : R :=
    (noPrev h 1 (of_decide_eq_true rfl) [(0,1)]
      (of_decide_eq_true rfl) ⟨m0,trivial⟩).elim
  have bad1 (m1 : ¬G.Adj 0 2) : R :=
    (noPrev h 2 (of_decide_eq_true rfl) [(0,2)]
      (of_decide_eq_true rfl) ⟨m1,trivial⟩).elim
  have bad2 (m2 : ¬G.Adj 0 3) : R :=
    (noPrev h 3 (of_decide_eq_true rfl) [(0,3)]
      (of_decide_eq_true rfl) ⟨m2,trivial⟩).elim
  have bad3 (m3 : ¬G.Adj 0 4) : R :=
    (noPrev h 4 (of_decide_eq_true rfl) [(0,4)]
      (of_decide_eq_true rfl) ⟨m3,trivial⟩).elim
  have win73 (m8 : ¬G.Adj 2 3) (m9 : ¬G.Adj 2 4) (m11 : ¬G.Adj 3 4) : R :=
    ⟨g073, List.mem_of_getElem? (i := 0) rfl, mask hu g073 [(2,3),(2,4),(3,4)] rfl ⟨m8,m9,m11,trivial⟩⟩
  have win74 (m5 : ¬G.Adj 1 3) (m6 : ¬G.Adj 1 4) (m11 : ¬G.Adj 3 4) : R :=
    ⟨g074, List.mem_of_getElem? (i := 1) rfl, mask hu g074 [(1,3),(1,4),(3,4)] rfl ⟨m5,m6,m11,trivial⟩⟩
  have win75 (m4 : ¬G.Adj 1 2) (m6 : ¬G.Adj 1 4) (m9 : ¬G.Adj 2 4) : R :=
    ⟨g075, List.mem_of_getElem? (i := 2) rfl, mask hu g075 [(1,2),(1,4),(2,4)] rfl ⟨m4,m6,m9,trivial⟩⟩
  have win76 (m4 : ¬G.Adj 1 2) (m5 : ¬G.Adj 1 3) (m8 : ¬G.Adj 2 3) : R :=
    ⟨g076, List.mem_of_getElem? (i := 3) rfl, mask hu g076 [(1,2),(1,3),(2,3)] rfl ⟨m4,m5,m8,trivial⟩⟩
  have win121 (m6 : ¬G.Adj 1 4) (m8 : ¬G.Adj 2 3) : R :=
    ⟨g121, List.mem_of_getElem? (i := 4) rfl, mask hu g121 [(1,4),(2,3)] rfl ⟨m6,m8,trivial⟩⟩
  have win122 (m5 : ¬G.Adj 1 3) (m9 : ¬G.Adj 2 4) : R :=
    ⟨g122, List.mem_of_getElem? (i := 5) rfl, mask hu g122 [(1,3),(2,4)] rfl ⟨m5,m9,trivial⟩⟩
  have win123 (m4 : ¬G.Adj 1 2) (m11 : ¬G.Adj 3 4) : R :=
    ⟨g123, List.mem_of_getElem? (i := 6) rfl, mask hu g123 [(1,2),(3,4)] rfl ⟨m4,m11,trivial⟩⟩
  have fork3
      (c1 : (¬G.Adj 0 2) → R)
      (c2 : (¬G.Adj 0 3) → R)
      (c3 : (¬G.Adj 0 4) → R)
      (c8 : (¬G.Adj 2 3) → R)
      (c9 : (¬G.Adj 2 4) → R)
      (c11 : (¬G.Adj 3 4) → R)
      : R :=
    Classical.byContradiction fun no ↦
      notComplete hf [0, 2, 3, 4] rfl
        ⟨⟨Classical.byContradiction (fun m ↦ no (c1 m)),
         Classical.byContradiction (fun m ↦ no (c2 m)),
         Classical.byContradiction (fun m ↦ no (c3 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c8 m)),
         Classical.byContradiction (fun m ↦ no (c9 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c11 m)),
         trivial⟩,
         trivial,
         trivial⟩
  have split0 (m4 : ¬G.Adj 1 2) (m5 : ¬G.Adj 1 3) : R :=
    fork3
      (fun m1 ↦ bad1 m1)
      (fun m2 ↦ bad2 m2)
      (fun m3 ↦ bad3 m3)
      (fun m8 ↦ win76 m4 m5 m8)
      (fun m9 ↦ win122 m5 m9)
      (fun m11 ↦ win123 m4 m11)
  have split1 (m4 : ¬G.Adj 1 2) (m6 : ¬G.Adj 1 4) : R :=
    fork3
      (fun m1 ↦ bad1 m1)
      (fun m2 ↦ bad2 m2)
      (fun m3 ↦ bad3 m3)
      (fun m8 ↦ win121 m6 m8)
      (fun m9 ↦ win75 m4 m6 m9)
      (fun m11 ↦ win123 m4 m11)
  have fork2
      (c0 : (¬G.Adj 0 1) → R)
      (c2 : (¬G.Adj 0 3) → R)
      (c3 : (¬G.Adj 0 4) → R)
      (c5 : (¬G.Adj 1 3) → R)
      (c6 : (¬G.Adj 1 4) → R)
      (c11 : (¬G.Adj 3 4) → R)
      : R :=
    Classical.byContradiction fun no ↦
      notComplete hf [0, 1, 3, 4] rfl
        ⟨⟨Classical.byContradiction (fun m ↦ no (c0 m)),
         Classical.byContradiction (fun m ↦ no (c2 m)),
         Classical.byContradiction (fun m ↦ no (c3 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c5 m)),
         Classical.byContradiction (fun m ↦ no (c6 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c11 m)),
         trivial⟩,
         trivial,
         trivial⟩
  have split2 (m4 : ¬G.Adj 1 2) : R :=
    fork2
      (fun m0 ↦ bad0 m0)
      (fun m2 ↦ bad2 m2)
      (fun m3 ↦ bad3 m3)
      (fun m5 ↦ split0 m4 m5)
      (fun m6 ↦ split1 m4 m6)
      (fun m11 ↦ win123 m4 m11)
  have split3 (m5 : ¬G.Adj 1 3) (m6 : ¬G.Adj 1 4) : R :=
    fork3
      (fun m1 ↦ bad1 m1)
      (fun m2 ↦ bad2 m2)
      (fun m3 ↦ bad3 m3)
      (fun m8 ↦ win121 m6 m8)
      (fun m9 ↦ win122 m5 m9)
      (fun m11 ↦ win74 m5 m6 m11)
  have fork1
      (c0 : (¬G.Adj 0 1) → R)
      (c1 : (¬G.Adj 0 2) → R)
      (c3 : (¬G.Adj 0 4) → R)
      (c4 : (¬G.Adj 1 2) → R)
      (c6 : (¬G.Adj 1 4) → R)
      (c9 : (¬G.Adj 2 4) → R)
      : R :=
    Classical.byContradiction fun no ↦
      notComplete hf [0, 1, 2, 4] rfl
        ⟨⟨Classical.byContradiction (fun m ↦ no (c0 m)),
         Classical.byContradiction (fun m ↦ no (c1 m)),
         Classical.byContradiction (fun m ↦ no (c3 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c4 m)),
         Classical.byContradiction (fun m ↦ no (c6 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c9 m)),
         trivial⟩,
         trivial,
         trivial⟩
  have split4 (m5 : ¬G.Adj 1 3) : R :=
    fork1
      (fun m0 ↦ bad0 m0)
      (fun m1 ↦ bad1 m1)
      (fun m3 ↦ bad3 m3)
      (fun m4 ↦ split0 m4 m5)
      (fun m6 ↦ split3 m5 m6)
      (fun m9 ↦ win122 m5 m9)
  have split5 (m4 : ¬G.Adj 1 2) (m8 : ¬G.Adj 2 3) : R :=
    fork2
      (fun m0 ↦ bad0 m0)
      (fun m2 ↦ bad2 m2)
      (fun m3 ↦ bad3 m3)
      (fun m5 ↦ win76 m4 m5 m8)
      (fun m6 ↦ win121 m6 m8)
      (fun m11 ↦ win123 m4 m11)
  have split6 (m8 : ¬G.Adj 2 3) (m9 : ¬G.Adj 2 4) : R :=
    fork2
      (fun m0 ↦ bad0 m0)
      (fun m2 ↦ bad2 m2)
      (fun m3 ↦ bad3 m3)
      (fun m5 ↦ win122 m5 m9)
      (fun m6 ↦ win121 m6 m8)
      (fun m11 ↦ win73 m8 m9 m11)
  have split7 (m8 : ¬G.Adj 2 3) : R :=
    fork1
      (fun m0 ↦ bad0 m0)
      (fun m1 ↦ bad1 m1)
      (fun m3 ↦ bad3 m3)
      (fun m4 ↦ split5 m4 m8)
      (fun m6 ↦ win121 m6 m8)
      (fun m9 ↦ split6 m8 m9)
  have fork0
      (c0 : (¬G.Adj 0 1) → R)
      (c1 : (¬G.Adj 0 2) → R)
      (c2 : (¬G.Adj 0 3) → R)
      (c4 : (¬G.Adj 1 2) → R)
      (c5 : (¬G.Adj 1 3) → R)
      (c8 : (¬G.Adj 2 3) → R)
      : R :=
    Classical.byContradiction fun no ↦
      notComplete hf [0, 1, 2, 3] rfl
        ⟨⟨Classical.byContradiction (fun m ↦ no (c0 m)),
         Classical.byContradiction (fun m ↦ no (c1 m)),
         Classical.byContradiction (fun m ↦ no (c2 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c4 m)),
         Classical.byContradiction (fun m ↦ no (c5 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c8 m)),
         trivial⟩,
         trivial,
         trivial⟩
  have split8 : R :=
    fork0
      (fun m0 ↦ bad0 m0)
      (fun m1 ↦ bad1 m1)
      (fun m2 ↦ bad2 m2)
      (fun m4 ↦ split2 m4)
      (fun m5 ↦ split4 m5)
      (fun m8 ↦ split7 m8)
  split8

-- B141.lean, upper_141_5. The original constraint splits and contradictions follow.
theorem lift_141_5 (G : SimpleGraph (Fin 6)) (h : Layered G 0 l141) (hf : G.CliqueFree 5) :
    ∃ E ∈ entries rows_141_5, G ≤ graph E :=
  let R := ∃ E ∈ entries rows_141_5, G ≤ graph E
  have hu := band_141 G h
  have bad0 (m0 : ¬G.Adj 0 1) : R :=
    (noPrev h 1 (of_decide_eq_true rfl) [(0,1)]
      (of_decide_eq_true rfl) ⟨m0,trivial⟩).elim
  have bad1 (m1 : ¬G.Adj 0 2) : R :=
    (noPrev h 2 (of_decide_eq_true rfl) [(0,2)]
      (of_decide_eq_true rfl) ⟨m1,trivial⟩).elim
  have bad2 (m2 : ¬G.Adj 0 3) : R :=
    (noPrev h 3 (of_decide_eq_true rfl) [(0,3)]
      (of_decide_eq_true rfl) ⟨m2,trivial⟩).elim
  have bad3 (m3 : ¬G.Adj 0 4) : R :=
    (noPrev h 4 (of_decide_eq_true rfl) [(0,4)]
      (of_decide_eq_true rfl) ⟨m3,trivial⟩).elim
  have win180 (m11 : ¬G.Adj 3 4) : R :=
    ⟨g180, List.mem_of_getElem? (i := 0) rfl, mask hu g180 [(3,4)] rfl ⟨m11,trivial⟩⟩
  have win181 (m9 : ¬G.Adj 2 4) : R :=
    ⟨g181, List.mem_of_getElem? (i := 1) rfl, mask hu g181 [(2,4)] rfl ⟨m9,trivial⟩⟩
  have win182 (m8 : ¬G.Adj 2 3) : R :=
    ⟨g182, List.mem_of_getElem? (i := 2) rfl, mask hu g182 [(2,3)] rfl ⟨m8,trivial⟩⟩
  have win183 (m6 : ¬G.Adj 1 4) : R :=
    ⟨g183, List.mem_of_getElem? (i := 3) rfl, mask hu g183 [(1,4)] rfl ⟨m6,trivial⟩⟩
  have win184 (m5 : ¬G.Adj 1 3) : R :=
    ⟨g184, List.mem_of_getElem? (i := 4) rfl, mask hu g184 [(1,3)] rfl ⟨m5,trivial⟩⟩
  have win185 (m4 : ¬G.Adj 1 2) : R :=
    ⟨g185, List.mem_of_getElem? (i := 5) rfl, mask hu g185 [(1,2)] rfl ⟨m4,trivial⟩⟩
  have fork0
      (c0 : (¬G.Adj 0 1) → R)
      (c1 : (¬G.Adj 0 2) → R)
      (c2 : (¬G.Adj 0 3) → R)
      (c3 : (¬G.Adj 0 4) → R)
      (c4 : (¬G.Adj 1 2) → R)
      (c5 : (¬G.Adj 1 3) → R)
      (c6 : (¬G.Adj 1 4) → R)
      (c8 : (¬G.Adj 2 3) → R)
      (c9 : (¬G.Adj 2 4) → R)
      (c11 : (¬G.Adj 3 4) → R)
      : R :=
    Classical.byContradiction fun no ↦
      notComplete hf [0, 1, 2, 3, 4] rfl
        ⟨⟨Classical.byContradiction (fun m ↦ no (c0 m)),
         Classical.byContradiction (fun m ↦ no (c1 m)),
         Classical.byContradiction (fun m ↦ no (c2 m)),
         Classical.byContradiction (fun m ↦ no (c3 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c4 m)),
         Classical.byContradiction (fun m ↦ no (c5 m)),
         Classical.byContradiction (fun m ↦ no (c6 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c8 m)),
         Classical.byContradiction (fun m ↦ no (c9 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c11 m)),
         trivial⟩,
         trivial,
         trivial⟩
  have split0 : R :=
    fork0
      (fun m0 ↦ bad0 m0)
      (fun m1 ↦ bad1 m1)
      (fun m2 ↦ bad2 m2)
      (fun m3 ↦ bad3 m3)
      (fun m4 ↦ win185 m4)
      (fun m5 ↦ win184 m5)
      (fun m6 ↦ win183 m6)
      (fun m8 ↦ win182 m8)
      (fun m9 ↦ win181 m9)
      (fun m11 ↦ win180 m11)
  split0

-- B141.lean, upper_141_6. The original constraint splits and contradictions follow.
theorem lift_141_6 (G : SimpleGraph (Fin 6)) (h : Layered G 0 l141) :
    ∃ E ∈ entries rows_141_6, G ≤ graph E :=
  let R := ∃ E ∈ entries rows_141_6, G ≤ graph E
  have hu := band_141 G h
  have win231 : R :=
    ⟨g231, List.mem_of_getElem? (i := 0) rfl, mask hu g231 [] rfl trivial⟩
  win231

-- B123.lean, upper_123_4. The original constraint splits and contradictions follow.
theorem lift_123_4 (G : SimpleGraph (Fin 6)) (h : Layered G 0 l123) (hf : G.CliqueFree 4) :
    ∃ E ∈ entries rows_123_4, G ≤ graph E :=
  let R := ∃ E ∈ entries rows_123_4, G ≤ graph E
  have hu := band_123 G h
  have bad2 (m3 : ¬G.Adj 1 3) (m6 : ¬G.Adj 2 3) : R :=
    (noPrev h 3 (of_decide_eq_true rfl) [(1,3),(2,3)]
      (of_decide_eq_true rfl) ⟨m3,m6,trivial⟩).elim
  have bad3 (m4 : ¬G.Adj 1 4) (m7 : ¬G.Adj 2 4) : R :=
    (noPrev h 4 (of_decide_eq_true rfl) [(1,4),(2,4)]
      (of_decide_eq_true rfl) ⟨m4,m7,trivial⟩).elim
  have bad4 (m5 : ¬G.Adj 1 5) (m8 : ¬G.Adj 2 5) : R :=
    (noPrev h 5 (of_decide_eq_true rfl) [(1,5),(2,5)]
      (of_decide_eq_true rfl) ⟨m5,m8,trivial⟩).elim
  have win30 (m9 : ¬G.Adj 3 4) (m10 : ¬G.Adj 3 5) (m11 : ¬G.Adj 4 5) : R :=
    ⟨g030, List.mem_of_getElem? (i := 0) rfl, mask hu g030 [(3,4),(3,5),(4,5)] rfl ⟨m9,m10,m11,trivial⟩⟩
  have win31 (m7 : ¬G.Adj 2 4) (m8 : ¬G.Adj 2 5) (m11 : ¬G.Adj 4 5) : R :=
    ⟨g031, List.mem_of_getElem? (i := 1) rfl, mask hu g031 [(2,4),(2,5),(4,5)] rfl ⟨m7,m8,m11,trivial⟩⟩
  have win32 (m6 : ¬G.Adj 2 3) (m8 : ¬G.Adj 2 5) (m10 : ¬G.Adj 3 5) : R :=
    ⟨g032, List.mem_of_getElem? (i := 2) rfl, mask hu g032 [(2,3),(2,5),(3,5)] rfl ⟨m6,m8,m10,trivial⟩⟩
  have win33 (m6 : ¬G.Adj 2 3) (m7 : ¬G.Adj 2 4) (m9 : ¬G.Adj 3 4) : R :=
    ⟨g033, List.mem_of_getElem? (i := 3) rfl, mask hu g033 [(2,3),(2,4),(3,4)] rfl ⟨m6,m7,m9,trivial⟩⟩
  have win37 (m4 : ¬G.Adj 1 4) (m5 : ¬G.Adj 1 5) (m11 : ¬G.Adj 4 5) : R :=
    ⟨g037, List.mem_of_getElem? (i := 4) rfl, mask hu g037 [(1,4),(1,5),(4,5)] rfl ⟨m4,m5,m11,trivial⟩⟩
  have win39 (m3 : ¬G.Adj 1 3) (m5 : ¬G.Adj 1 5) (m10 : ¬G.Adj 3 5) : R :=
    ⟨g039, List.mem_of_getElem? (i := 5) rfl, mask hu g039 [(1,3),(1,5),(3,5)] rfl ⟨m3,m5,m10,trivial⟩⟩
  have win41 (m3 : ¬G.Adj 1 3) (m4 : ¬G.Adj 1 4) (m9 : ¬G.Adj 3 4) : R :=
    ⟨g041, List.mem_of_getElem? (i := 6) rfl, mask hu g041 [(1,3),(1,4),(3,4)] rfl ⟨m3,m4,m9,trivial⟩⟩
  have win57 (m8 : ¬G.Adj 2 5) (m9 : ¬G.Adj 3 4) : R :=
    ⟨g057, List.mem_of_getElem? (i := 7) rfl, mask hu g057 [(2,5),(3,4)] rfl ⟨m8,m9,trivial⟩⟩
  have win58 (m7 : ¬G.Adj 2 4) (m10 : ¬G.Adj 3 5) : R :=
    ⟨g058, List.mem_of_getElem? (i := 8) rfl, mask hu g058 [(2,4),(3,5)] rfl ⟨m7,m10,trivial⟩⟩
  have win59 (m6 : ¬G.Adj 2 3) (m11 : ¬G.Adj 4 5) : R :=
    ⟨g059, List.mem_of_getElem? (i := 9) rfl, mask hu g059 [(2,3),(4,5)] rfl ⟨m6,m11,trivial⟩⟩
  have win60 (m5 : ¬G.Adj 1 5) (m9 : ¬G.Adj 3 4) : R :=
    ⟨g060, List.mem_of_getElem? (i := 10) rfl, mask hu g060 [(1,5),(3,4)] rfl ⟨m5,m9,trivial⟩⟩
  have win62 (m5 : ¬G.Adj 1 5) (m7 : ¬G.Adj 2 4) : R :=
    ⟨g062, List.mem_of_getElem? (i := 11) rfl, mask hu g062 [(1,5),(2,4)] rfl ⟨m5,m7,trivial⟩⟩
  have win63 (m5 : ¬G.Adj 1 5) (m6 : ¬G.Adj 2 3) : R :=
    ⟨g063, List.mem_of_getElem? (i := 12) rfl, mask hu g063 [(1,5),(2,3)] rfl ⟨m5,m6,trivial⟩⟩
  have win64 (m4 : ¬G.Adj 1 4) (m10 : ¬G.Adj 3 5) : R :=
    ⟨g064, List.mem_of_getElem? (i := 13) rfl, mask hu g064 [(1,4),(3,5)] rfl ⟨m4,m10,trivial⟩⟩
  have win65 (m4 : ¬G.Adj 1 4) (m8 : ¬G.Adj 2 5) : R :=
    ⟨g065, List.mem_of_getElem? (i := 14) rfl, mask hu g065 [(1,4),(2,5)] rfl ⟨m4,m8,trivial⟩⟩
  have win66 (m4 : ¬G.Adj 1 4) (m6 : ¬G.Adj 2 3) : R :=
    ⟨g066, List.mem_of_getElem? (i := 15) rfl, mask hu g066 [(1,4),(2,3)] rfl ⟨m4,m6,trivial⟩⟩
  have win67 (m3 : ¬G.Adj 1 3) (m11 : ¬G.Adj 4 5) : R :=
    ⟨g067, List.mem_of_getElem? (i := 16) rfl, mask hu g067 [(1,3),(4,5)] rfl ⟨m3,m11,trivial⟩⟩
  have win68 (m3 : ¬G.Adj 1 3) (m8 : ¬G.Adj 2 5) : R :=
    ⟨g068, List.mem_of_getElem? (i := 17) rfl, mask hu g068 [(1,3),(2,5)] rfl ⟨m3,m8,trivial⟩⟩
  have win69 (m3 : ¬G.Adj 1 3) (m7 : ¬G.Adj 2 4) : R :=
    ⟨g069, List.mem_of_getElem? (i := 18) rfl, mask hu g069 [(1,3),(2,4)] rfl ⟨m3,m7,trivial⟩⟩
  have win70 (m2 : ¬G.Adj 1 2) (m11 : ¬G.Adj 4 5) : R :=
    ⟨g070, List.mem_of_getElem? (i := 19) rfl, mask hu g070 [(1,2),(4,5)] rfl ⟨m2,m11,trivial⟩⟩
  have win71 (m2 : ¬G.Adj 1 2) (m10 : ¬G.Adj 3 5) : R :=
    ⟨g071, List.mem_of_getElem? (i := 20) rfl, mask hu g071 [(1,2),(3,5)] rfl ⟨m2,m10,trivial⟩⟩
  have win72 (m2 : ¬G.Adj 1 2) (m9 : ¬G.Adj 3 4) : R :=
    ⟨g072, List.mem_of_getElem? (i := 21) rfl, mask hu g072 [(1,2),(3,4)] rfl ⟨m2,m9,trivial⟩⟩
  have fork4
      (c6 : (¬G.Adj 2 3) → R)
      (c7 : (¬G.Adj 2 4) → R)
      (c8 : (¬G.Adj 2 5) → R)
      (c9 : (¬G.Adj 3 4) → R)
      (c10 : (¬G.Adj 3 5) → R)
      (c11 : (¬G.Adj 4 5) → R)
      : R :=
    Classical.byContradiction fun no ↦
      notComplete hf [2, 3, 4, 5] rfl
        ⟨⟨Classical.byContradiction (fun m ↦ no (c6 m)),
         Classical.byContradiction (fun m ↦ no (c7 m)),
         Classical.byContradiction (fun m ↦ no (c8 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c9 m)),
         Classical.byContradiction (fun m ↦ no (c10 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c11 m)),
         trivial⟩,
         trivial,
         trivial⟩
  have split0 (m2 : ¬G.Adj 1 2) (m3 : ¬G.Adj 1 3) : R :=
    fork4
      (fun m6 ↦ bad2 m3 m6)
      (fun m7 ↦ win69 m3 m7)
      (fun m8 ↦ win68 m3 m8)
      (fun m9 ↦ win72 m2 m9)
      (fun m10 ↦ win71 m2 m10)
      (fun m11 ↦ win67 m3 m11)
  have split1 (m2 : ¬G.Adj 1 2) (m4 : ¬G.Adj 1 4) : R :=
    fork4
      (fun m6 ↦ win66 m4 m6)
      (fun m7 ↦ bad3 m4 m7)
      (fun m8 ↦ win65 m4 m8)
      (fun m9 ↦ win72 m2 m9)
      (fun m10 ↦ win64 m4 m10)
      (fun m11 ↦ win70 m2 m11)
  have split2 (m2 : ¬G.Adj 1 2) (m5 : ¬G.Adj 1 5) : R :=
    fork4
      (fun m6 ↦ win63 m5 m6)
      (fun m7 ↦ win62 m5 m7)
      (fun m8 ↦ bad4 m5 m8)
      (fun m9 ↦ win60 m5 m9)
      (fun m10 ↦ win71 m2 m10)
      (fun m11 ↦ win70 m2 m11)
  have fork3
      (c3 : (¬G.Adj 1 3) → R)
      (c4 : (¬G.Adj 1 4) → R)
      (c5 : (¬G.Adj 1 5) → R)
      (c9 : (¬G.Adj 3 4) → R)
      (c10 : (¬G.Adj 3 5) → R)
      (c11 : (¬G.Adj 4 5) → R)
      : R :=
    Classical.byContradiction fun no ↦
      notComplete hf [1, 3, 4, 5] rfl
        ⟨⟨Classical.byContradiction (fun m ↦ no (c3 m)),
         Classical.byContradiction (fun m ↦ no (c4 m)),
         Classical.byContradiction (fun m ↦ no (c5 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c9 m)),
         Classical.byContradiction (fun m ↦ no (c10 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c11 m)),
         trivial⟩,
         trivial,
         trivial⟩
  have split3 (m2 : ¬G.Adj 1 2) : R :=
    fork3
      (fun m3 ↦ split0 m2 m3)
      (fun m4 ↦ split1 m2 m4)
      (fun m5 ↦ split2 m2 m5)
      (fun m9 ↦ win72 m2 m9)
      (fun m10 ↦ win71 m2 m10)
      (fun m11 ↦ win70 m2 m11)
  have split4 (m3 : ¬G.Adj 1 3) (m4 : ¬G.Adj 1 4) : R :=
    fork4
      (fun m6 ↦ bad2 m3 m6)
      (fun m7 ↦ bad3 m4 m7)
      (fun m8 ↦ win65 m4 m8)
      (fun m9 ↦ win41 m3 m4 m9)
      (fun m10 ↦ win64 m4 m10)
      (fun m11 ↦ win67 m3 m11)
  have split5 (m3 : ¬G.Adj 1 3) (m5 : ¬G.Adj 1 5) : R :=
    fork4
      (fun m6 ↦ bad2 m3 m6)
      (fun m7 ↦ win62 m5 m7)
      (fun m8 ↦ bad4 m5 m8)
      (fun m9 ↦ win60 m5 m9)
      (fun m10 ↦ win39 m3 m5 m10)
      (fun m11 ↦ win67 m3 m11)
  have fork2
      (c2 : (¬G.Adj 1 2) → R)
      (c4 : (¬G.Adj 1 4) → R)
      (c5 : (¬G.Adj 1 5) → R)
      (c7 : (¬G.Adj 2 4) → R)
      (c8 : (¬G.Adj 2 5) → R)
      (c11 : (¬G.Adj 4 5) → R)
      : R :=
    Classical.byContradiction fun no ↦
      notComplete hf [1, 2, 4, 5] rfl
        ⟨⟨Classical.byContradiction (fun m ↦ no (c2 m)),
         Classical.byContradiction (fun m ↦ no (c4 m)),
         Classical.byContradiction (fun m ↦ no (c5 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c7 m)),
         Classical.byContradiction (fun m ↦ no (c8 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c11 m)),
         trivial⟩,
         trivial,
         trivial⟩
  have split6 (m3 : ¬G.Adj 1 3) : R :=
    fork2
      (fun m2 ↦ split0 m2 m3)
      (fun m4 ↦ split4 m3 m4)
      (fun m5 ↦ split5 m3 m5)
      (fun m7 ↦ win69 m3 m7)
      (fun m8 ↦ win68 m3 m8)
      (fun m11 ↦ win67 m3 m11)
  have split7 (m4 : ¬G.Adj 1 4) (m5 : ¬G.Adj 1 5) : R :=
    fork4
      (fun m6 ↦ win63 m5 m6)
      (fun m7 ↦ bad3 m4 m7)
      (fun m8 ↦ bad4 m5 m8)
      (fun m9 ↦ win60 m5 m9)
      (fun m10 ↦ win64 m4 m10)
      (fun m11 ↦ win37 m4 m5 m11)
  have fork1
      (c2 : (¬G.Adj 1 2) → R)
      (c3 : (¬G.Adj 1 3) → R)
      (c5 : (¬G.Adj 1 5) → R)
      (c6 : (¬G.Adj 2 3) → R)
      (c8 : (¬G.Adj 2 5) → R)
      (c10 : (¬G.Adj 3 5) → R)
      : R :=
    Classical.byContradiction fun no ↦
      notComplete hf [1, 2, 3, 5] rfl
        ⟨⟨Classical.byContradiction (fun m ↦ no (c2 m)),
         Classical.byContradiction (fun m ↦ no (c3 m)),
         Classical.byContradiction (fun m ↦ no (c5 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c6 m)),
         Classical.byContradiction (fun m ↦ no (c8 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c10 m)),
         trivial⟩,
         trivial,
         trivial⟩
  have split8 (m4 : ¬G.Adj 1 4) : R :=
    fork1
      (fun m2 ↦ split1 m2 m4)
      (fun m3 ↦ split4 m3 m4)
      (fun m5 ↦ split7 m4 m5)
      (fun m6 ↦ win66 m4 m6)
      (fun m8 ↦ win65 m4 m8)
      (fun m10 ↦ win64 m4 m10)
  have split9 (m2 : ¬G.Adj 1 2) (m6 : ¬G.Adj 2 3) : R :=
    fork3
      (fun m3 ↦ bad2 m3 m6)
      (fun m4 ↦ win66 m4 m6)
      (fun m5 ↦ win63 m5 m6)
      (fun m9 ↦ win72 m2 m9)
      (fun m10 ↦ win71 m2 m10)
      (fun m11 ↦ win59 m6 m11)
  have split10 (m6 : ¬G.Adj 2 3) (m7 : ¬G.Adj 2 4) : R :=
    fork3
      (fun m3 ↦ bad2 m3 m6)
      (fun m4 ↦ bad3 m4 m7)
      (fun m5 ↦ win62 m5 m7)
      (fun m9 ↦ win33 m6 m7 m9)
      (fun m10 ↦ win58 m7 m10)
      (fun m11 ↦ win59 m6 m11)
  have split11 (m6 : ¬G.Adj 2 3) (m8 : ¬G.Adj 2 5) : R :=
    fork3
      (fun m3 ↦ bad2 m3 m6)
      (fun m4 ↦ win65 m4 m8)
      (fun m5 ↦ bad4 m5 m8)
      (fun m9 ↦ win57 m8 m9)
      (fun m10 ↦ win32 m6 m8 m10)
      (fun m11 ↦ win59 m6 m11)
  have split12 (m6 : ¬G.Adj 2 3) : R :=
    fork2
      (fun m2 ↦ split9 m2 m6)
      (fun m4 ↦ win66 m4 m6)
      (fun m5 ↦ win63 m5 m6)
      (fun m7 ↦ split10 m6 m7)
      (fun m8 ↦ split11 m6 m8)
      (fun m11 ↦ win59 m6 m11)
  have split13 (m2 : ¬G.Adj 1 2) (m7 : ¬G.Adj 2 4) : R :=
    fork3
      (fun m3 ↦ win69 m3 m7)
      (fun m4 ↦ bad3 m4 m7)
      (fun m5 ↦ win62 m5 m7)
      (fun m9 ↦ win72 m2 m9)
      (fun m10 ↦ win58 m7 m10)
      (fun m11 ↦ win70 m2 m11)
  have split14 (m7 : ¬G.Adj 2 4) (m8 : ¬G.Adj 2 5) : R :=
    fork3
      (fun m3 ↦ win68 m3 m8)
      (fun m4 ↦ bad3 m4 m7)
      (fun m5 ↦ bad4 m5 m8)
      (fun m9 ↦ win57 m8 m9)
      (fun m10 ↦ win58 m7 m10)
      (fun m11 ↦ win31 m7 m8 m11)
  have split15 (m7 : ¬G.Adj 2 4) : R :=
    fork1
      (fun m2 ↦ split13 m2 m7)
      (fun m3 ↦ win69 m3 m7)
      (fun m5 ↦ win62 m5 m7)
      (fun m6 ↦ split10 m6 m7)
      (fun m8 ↦ split14 m7 m8)
      (fun m10 ↦ win58 m7 m10)
  have split16 (m3 : ¬G.Adj 1 3) (m9 : ¬G.Adj 3 4) : R :=
    fork2
      (fun m2 ↦ win72 m2 m9)
      (fun m4 ↦ win41 m3 m4 m9)
      (fun m5 ↦ win60 m5 m9)
      (fun m7 ↦ win69 m3 m7)
      (fun m8 ↦ win57 m8 m9)
      (fun m11 ↦ win67 m3 m11)
  have split17 (m6 : ¬G.Adj 2 3) (m9 : ¬G.Adj 3 4) : R :=
    fork2
      (fun m2 ↦ win72 m2 m9)
      (fun m4 ↦ win66 m4 m6)
      (fun m5 ↦ win60 m5 m9)
      (fun m7 ↦ win33 m6 m7 m9)
      (fun m8 ↦ win57 m8 m9)
      (fun m11 ↦ win59 m6 m11)
  have split18 (m9 : ¬G.Adj 3 4) (m10 : ¬G.Adj 3 5) : R :=
    fork2
      (fun m2 ↦ win71 m2 m10)
      (fun m4 ↦ win64 m4 m10)
      (fun m5 ↦ win60 m5 m9)
      (fun m7 ↦ win58 m7 m10)
      (fun m8 ↦ win57 m8 m9)
      (fun m11 ↦ win30 m9 m10 m11)
  have split19 (m9 : ¬G.Adj 3 4) : R :=
    fork1
      (fun m2 ↦ win72 m2 m9)
      (fun m3 ↦ split16 m3 m9)
      (fun m5 ↦ win60 m5 m9)
      (fun m6 ↦ split17 m6 m9)
      (fun m8 ↦ win57 m8 m9)
      (fun m10 ↦ split18 m9 m10)
  have fork0
      (c2 : (¬G.Adj 1 2) → R)
      (c3 : (¬G.Adj 1 3) → R)
      (c4 : (¬G.Adj 1 4) → R)
      (c6 : (¬G.Adj 2 3) → R)
      (c7 : (¬G.Adj 2 4) → R)
      (c9 : (¬G.Adj 3 4) → R)
      : R :=
    Classical.byContradiction fun no ↦
      notComplete hf [1, 2, 3, 4] rfl
        ⟨⟨Classical.byContradiction (fun m ↦ no (c2 m)),
         Classical.byContradiction (fun m ↦ no (c3 m)),
         Classical.byContradiction (fun m ↦ no (c4 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c6 m)),
         Classical.byContradiction (fun m ↦ no (c7 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c9 m)),
         trivial⟩,
         trivial,
         trivial⟩
  have split20 : R :=
    fork0
      (fun m2 ↦ split3 m2)
      (fun m3 ↦ split6 m3)
      (fun m4 ↦ split8 m4)
      (fun m6 ↦ split12 m6)
      (fun m7 ↦ split15 m7)
      (fun m9 ↦ split19 m9)
  split20

-- B123.lean, upper_123_5. The original constraint splits and contradictions follow.
theorem lift_123_5 (G : SimpleGraph (Fin 6)) (h : Layered G 0 l123) (hf : G.CliqueFree 5) :
    ∃ E ∈ entries rows_123_5, G ≤ graph E :=
  let R := ∃ E ∈ entries rows_123_5, G ≤ graph E
  have hu := band_123 G h
  have win86 (m11 : ¬G.Adj 4 5) : R :=
    ⟨g086, List.mem_of_getElem? (i := 0) rfl, mask hu g086 [(4,5)] rfl ⟨m11,trivial⟩⟩
  have win87 (m10 : ¬G.Adj 3 5) : R :=
    ⟨g087, List.mem_of_getElem? (i := 1) rfl, mask hu g087 [(3,5)] rfl ⟨m10,trivial⟩⟩
  have win88 (m9 : ¬G.Adj 3 4) : R :=
    ⟨g088, List.mem_of_getElem? (i := 2) rfl, mask hu g088 [(3,4)] rfl ⟨m9,trivial⟩⟩
  have win89 (m8 : ¬G.Adj 2 5) : R :=
    ⟨g089, List.mem_of_getElem? (i := 3) rfl, mask hu g089 [(2,5)] rfl ⟨m8,trivial⟩⟩
  have win90 (m7 : ¬G.Adj 2 4) : R :=
    ⟨g090, List.mem_of_getElem? (i := 4) rfl, mask hu g090 [(2,4)] rfl ⟨m7,trivial⟩⟩
  have win91 (m6 : ¬G.Adj 2 3) : R :=
    ⟨g091, List.mem_of_getElem? (i := 5) rfl, mask hu g091 [(2,3)] rfl ⟨m6,trivial⟩⟩
  have win92 (m5 : ¬G.Adj 1 5) : R :=
    ⟨g092, List.mem_of_getElem? (i := 6) rfl, mask hu g092 [(1,5)] rfl ⟨m5,trivial⟩⟩
  have win93 (m4 : ¬G.Adj 1 4) : R :=
    ⟨g093, List.mem_of_getElem? (i := 7) rfl, mask hu g093 [(1,4)] rfl ⟨m4,trivial⟩⟩
  have win94 (m3 : ¬G.Adj 1 3) : R :=
    ⟨g094, List.mem_of_getElem? (i := 8) rfl, mask hu g094 [(1,3)] rfl ⟨m3,trivial⟩⟩
  have win95 (m2 : ¬G.Adj 1 2) : R :=
    ⟨g095, List.mem_of_getElem? (i := 9) rfl, mask hu g095 [(1,2)] rfl ⟨m2,trivial⟩⟩
  have fork0
      (c2 : (¬G.Adj 1 2) → R)
      (c3 : (¬G.Adj 1 3) → R)
      (c4 : (¬G.Adj 1 4) → R)
      (c5 : (¬G.Adj 1 5) → R)
      (c6 : (¬G.Adj 2 3) → R)
      (c7 : (¬G.Adj 2 4) → R)
      (c8 : (¬G.Adj 2 5) → R)
      (c9 : (¬G.Adj 3 4) → R)
      (c10 : (¬G.Adj 3 5) → R)
      (c11 : (¬G.Adj 4 5) → R)
      : R :=
    Classical.byContradiction fun no ↦
      notComplete hf [1, 2, 3, 4, 5] rfl
        ⟨⟨Classical.byContradiction (fun m ↦ no (c2 m)),
         Classical.byContradiction (fun m ↦ no (c3 m)),
         Classical.byContradiction (fun m ↦ no (c4 m)),
         Classical.byContradiction (fun m ↦ no (c5 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c6 m)),
         Classical.byContradiction (fun m ↦ no (c7 m)),
         Classical.byContradiction (fun m ↦ no (c8 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c9 m)),
         Classical.byContradiction (fun m ↦ no (c10 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c11 m)),
         trivial⟩,
         trivial,
         trivial⟩
  have split0 : R :=
    fork0
      (fun m2 ↦ win95 m2)
      (fun m3 ↦ win94 m3)
      (fun m4 ↦ win93 m4)
      (fun m5 ↦ win92 m5)
      (fun m6 ↦ win91 m6)
      (fun m7 ↦ win90 m7)
      (fun m8 ↦ win89 m8)
      (fun m9 ↦ win88 m9)
      (fun m10 ↦ win87 m10)
      (fun m11 ↦ win86 m11)
  split0

-- B123.lean, upper_123_6. The original constraint splits and contradictions follow.
theorem lift_123_6 (G : SimpleGraph (Fin 6)) (h : Layered G 0 l123) :
    ∃ E ∈ entries rows_123_6, G ≤ graph E :=
  let R := ∃ E ∈ entries rows_123_6, G ≤ graph E
  have hu := band_123 G h
  have win134 : R :=
    ⟨g134, List.mem_of_getElem? (i := 0) rfl, mask hu g134 [] rfl trivial⟩
  win134

-- B132.lean, upper_132_4. The original constraint splits and contradictions follow.
theorem lift_132_4 (G : SimpleGraph (Fin 6)) (h : Layered G 0 l132) (hf : G.CliqueFree 4) :
    ∃ E ∈ entries rows_132_4, G ≤ graph E :=
  let R := ∃ E ∈ entries rows_132_4, G ≤ graph E
  have hu := band_132 G h
  have bad0 (m0 : ¬G.Adj 0 1) : R :=
    (noPrev h 1 (of_decide_eq_true rfl) [(0,1)]
      (of_decide_eq_true rfl) ⟨m0,trivial⟩).elim
  have bad1 (m1 : ¬G.Adj 0 2) : R :=
    (noPrev h 2 (of_decide_eq_true rfl) [(0,2)]
      (of_decide_eq_true rfl) ⟨m1,trivial⟩).elim
  have bad2 (m2 : ¬G.Adj 0 3) : R :=
    (noPrev h 3 (of_decide_eq_true rfl) [(0,3)]
      (of_decide_eq_true rfl) ⟨m2,trivial⟩).elim
  have win44 (m7 : ¬G.Adj 2 3) (m9 : ¬G.Adj 2 5) (m11 : ¬G.Adj 3 5) : R :=
    ⟨g044, List.mem_of_getElem? (i := 0) rfl, mask hu g044 [(2,3),(2,5),(3,5)] rfl ⟨m7,m9,m11,trivial⟩⟩
  have win45 (m7 : ¬G.Adj 2 3) (m9 : ¬G.Adj 2 5) (m10 : ¬G.Adj 3 4) : R :=
    ⟨g045, List.mem_of_getElem? (i := 1) rfl, mask hu g045 [(2,3),(2,5),(3,4)] rfl ⟨m7,m9,m10,trivial⟩⟩
  have win46 (m7 : ¬G.Adj 2 3) (m8 : ¬G.Adj 2 4) (m11 : ¬G.Adj 3 5) : R :=
    ⟨g046, List.mem_of_getElem? (i := 2) rfl, mask hu g046 [(2,3),(2,4),(3,5)] rfl ⟨m7,m8,m11,trivial⟩⟩
  have win47 (m7 : ¬G.Adj 2 3) (m8 : ¬G.Adj 2 4) (m10 : ¬G.Adj 3 4) : R :=
    ⟨g047, List.mem_of_getElem? (i := 3) rfl, mask hu g047 [(2,3),(2,4),(3,4)] rfl ⟨m7,m8,m10,trivial⟩⟩
  have win48 (m4 : ¬G.Adj 1 3) (m6 : ¬G.Adj 1 5) (m11 : ¬G.Adj 3 5) : R :=
    ⟨g048, List.mem_of_getElem? (i := 4) rfl, mask hu g048 [(1,3),(1,5),(3,5)] rfl ⟨m4,m6,m11,trivial⟩⟩
  have win49 (m4 : ¬G.Adj 1 3) (m6 : ¬G.Adj 1 5) (m10 : ¬G.Adj 3 4) : R :=
    ⟨g049, List.mem_of_getElem? (i := 5) rfl, mask hu g049 [(1,3),(1,5),(3,4)] rfl ⟨m4,m6,m10,trivial⟩⟩
  have win50 (m4 : ¬G.Adj 1 3) (m5 : ¬G.Adj 1 4) (m11 : ¬G.Adj 3 5) : R :=
    ⟨g050, List.mem_of_getElem? (i := 6) rfl, mask hu g050 [(1,3),(1,4),(3,5)] rfl ⟨m4,m5,m11,trivial⟩⟩
  have win51 (m4 : ¬G.Adj 1 3) (m5 : ¬G.Adj 1 4) (m10 : ¬G.Adj 3 4) : R :=
    ⟨g051, List.mem_of_getElem? (i := 7) rfl, mask hu g051 [(1,3),(1,4),(3,4)] rfl ⟨m4,m5,m10,trivial⟩⟩
  have win52 (m3 : ¬G.Adj 1 2) (m6 : ¬G.Adj 1 5) (m9 : ¬G.Adj 2 5) : R :=
    ⟨g052, List.mem_of_getElem? (i := 8) rfl, mask hu g052 [(1,2),(1,5),(2,5)] rfl ⟨m3,m6,m9,trivial⟩⟩
  have win53 (m3 : ¬G.Adj 1 2) (m6 : ¬G.Adj 1 5) (m8 : ¬G.Adj 2 4) : R :=
    ⟨g053, List.mem_of_getElem? (i := 9) rfl, mask hu g053 [(1,2),(1,5),(2,4)] rfl ⟨m3,m6,m8,trivial⟩⟩
  have win54 (m3 : ¬G.Adj 1 2) (m5 : ¬G.Adj 1 4) (m9 : ¬G.Adj 2 5) : R :=
    ⟨g054, List.mem_of_getElem? (i := 10) rfl, mask hu g054 [(1,2),(1,4),(2,5)] rfl ⟨m3,m5,m9,trivial⟩⟩
  have win55 (m3 : ¬G.Adj 1 2) (m5 : ¬G.Adj 1 4) (m8 : ¬G.Adj 2 4) : R :=
    ⟨g055, List.mem_of_getElem? (i := 11) rfl, mask hu g055 [(1,2),(1,4),(2,4)] rfl ⟨m3,m5,m8,trivial⟩⟩
  have win56 (m3 : ¬G.Adj 1 2) (m4 : ¬G.Adj 1 3) (m7 : ¬G.Adj 2 3) : R :=
    ⟨g056, List.mem_of_getElem? (i := 12) rfl, mask hu g056 [(1,2),(1,3),(2,3)] rfl ⟨m3,m4,m7,trivial⟩⟩
  have win77 (m7 : ¬G.Adj 2 3) (m12 : ¬G.Adj 4 5) : R :=
    ⟨g077, List.mem_of_getElem? (i := 13) rfl, mask hu g077 [(2,3),(4,5)] rfl ⟨m7,m12,trivial⟩⟩
  have win78 (m6 : ¬G.Adj 1 5) (m7 : ¬G.Adj 2 3) : R :=
    ⟨g078, List.mem_of_getElem? (i := 14) rfl, mask hu g078 [(1,5),(2,3)] rfl ⟨m6,m7,trivial⟩⟩
  have win79 (m5 : ¬G.Adj 1 4) (m7 : ¬G.Adj 2 3) : R :=
    ⟨g079, List.mem_of_getElem? (i := 15) rfl, mask hu g079 [(1,4),(2,3)] rfl ⟨m5,m7,trivial⟩⟩
  have win80 (m4 : ¬G.Adj 1 3) (m12 : ¬G.Adj 4 5) : R :=
    ⟨g080, List.mem_of_getElem? (i := 16) rfl, mask hu g080 [(1,3),(4,5)] rfl ⟨m4,m12,trivial⟩⟩
  have win81 (m4 : ¬G.Adj 1 3) (m9 : ¬G.Adj 2 5) : R :=
    ⟨g081, List.mem_of_getElem? (i := 17) rfl, mask hu g081 [(1,3),(2,5)] rfl ⟨m4,m9,trivial⟩⟩
  have win82 (m4 : ¬G.Adj 1 3) (m8 : ¬G.Adj 2 4) : R :=
    ⟨g082, List.mem_of_getElem? (i := 18) rfl, mask hu g082 [(1,3),(2,4)] rfl ⟨m4,m8,trivial⟩⟩
  have win83 (m3 : ¬G.Adj 1 2) (m12 : ¬G.Adj 4 5) : R :=
    ⟨g083, List.mem_of_getElem? (i := 19) rfl, mask hu g083 [(1,2),(4,5)] rfl ⟨m3,m12,trivial⟩⟩
  have win84 (m3 : ¬G.Adj 1 2) (m11 : ¬G.Adj 3 5) : R :=
    ⟨g084, List.mem_of_getElem? (i := 20) rfl, mask hu g084 [(1,2),(3,5)] rfl ⟨m3,m11,trivial⟩⟩
  have win85 (m3 : ¬G.Adj 1 2) (m10 : ¬G.Adj 3 4) : R :=
    ⟨g085, List.mem_of_getElem? (i := 21) rfl, mask hu g085 [(1,2),(3,4)] rfl ⟨m3,m10,trivial⟩⟩
  have fork5
      (c7 : (¬G.Adj 2 3) → R)
      (c8 : (¬G.Adj 2 4) → R)
      (c9 : (¬G.Adj 2 5) → R)
      (c10 : (¬G.Adj 3 4) → R)
      (c11 : (¬G.Adj 3 5) → R)
      (c12 : (¬G.Adj 4 5) → R)
      : R :=
    Classical.byContradiction fun no ↦
      notComplete hf [2, 3, 4, 5] rfl
        ⟨⟨Classical.byContradiction (fun m ↦ no (c7 m)),
         Classical.byContradiction (fun m ↦ no (c8 m)),
         Classical.byContradiction (fun m ↦ no (c9 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c10 m)),
         Classical.byContradiction (fun m ↦ no (c11 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c12 m)),
         trivial⟩,
         trivial,
         trivial⟩
  have split0 (m3 : ¬G.Adj 1 2) (m4 : ¬G.Adj 1 3) : R :=
    fork5
      (fun m7 ↦ win56 m3 m4 m7)
      (fun m8 ↦ win82 m4 m8)
      (fun m9 ↦ win81 m4 m9)
      (fun m10 ↦ win85 m3 m10)
      (fun m11 ↦ win84 m3 m11)
      (fun m12 ↦ win80 m4 m12)
  have split1 (m3 : ¬G.Adj 1 2) (m5 : ¬G.Adj 1 4) : R :=
    fork5
      (fun m7 ↦ win79 m5 m7)
      (fun m8 ↦ win55 m3 m5 m8)
      (fun m9 ↦ win54 m3 m5 m9)
      (fun m10 ↦ win85 m3 m10)
      (fun m11 ↦ win84 m3 m11)
      (fun m12 ↦ win83 m3 m12)
  have split2 (m3 : ¬G.Adj 1 2) (m6 : ¬G.Adj 1 5) : R :=
    fork5
      (fun m7 ↦ win78 m6 m7)
      (fun m8 ↦ win53 m3 m6 m8)
      (fun m9 ↦ win52 m3 m6 m9)
      (fun m10 ↦ win85 m3 m10)
      (fun m11 ↦ win84 m3 m11)
      (fun m12 ↦ win83 m3 m12)
  have fork4
      (c4 : (¬G.Adj 1 3) → R)
      (c5 : (¬G.Adj 1 4) → R)
      (c6 : (¬G.Adj 1 5) → R)
      (c10 : (¬G.Adj 3 4) → R)
      (c11 : (¬G.Adj 3 5) → R)
      (c12 : (¬G.Adj 4 5) → R)
      : R :=
    Classical.byContradiction fun no ↦
      notComplete hf [1, 3, 4, 5] rfl
        ⟨⟨Classical.byContradiction (fun m ↦ no (c4 m)),
         Classical.byContradiction (fun m ↦ no (c5 m)),
         Classical.byContradiction (fun m ↦ no (c6 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c10 m)),
         Classical.byContradiction (fun m ↦ no (c11 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c12 m)),
         trivial⟩,
         trivial,
         trivial⟩
  have split3 (m3 : ¬G.Adj 1 2) : R :=
    fork4
      (fun m4 ↦ split0 m3 m4)
      (fun m5 ↦ split1 m3 m5)
      (fun m6 ↦ split2 m3 m6)
      (fun m10 ↦ win85 m3 m10)
      (fun m11 ↦ win84 m3 m11)
      (fun m12 ↦ win83 m3 m12)
  have split4 (m4 : ¬G.Adj 1 3) (m5 : ¬G.Adj 1 4) : R :=
    fork5
      (fun m7 ↦ win79 m5 m7)
      (fun m8 ↦ win82 m4 m8)
      (fun m9 ↦ win81 m4 m9)
      (fun m10 ↦ win51 m4 m5 m10)
      (fun m11 ↦ win50 m4 m5 m11)
      (fun m12 ↦ win80 m4 m12)
  have split5 (m4 : ¬G.Adj 1 3) (m6 : ¬G.Adj 1 5) : R :=
    fork5
      (fun m7 ↦ win78 m6 m7)
      (fun m8 ↦ win82 m4 m8)
      (fun m9 ↦ win81 m4 m9)
      (fun m10 ↦ win49 m4 m6 m10)
      (fun m11 ↦ win48 m4 m6 m11)
      (fun m12 ↦ win80 m4 m12)
  have fork3
      (c3 : (¬G.Adj 1 2) → R)
      (c5 : (¬G.Adj 1 4) → R)
      (c6 : (¬G.Adj 1 5) → R)
      (c8 : (¬G.Adj 2 4) → R)
      (c9 : (¬G.Adj 2 5) → R)
      (c12 : (¬G.Adj 4 5) → R)
      : R :=
    Classical.byContradiction fun no ↦
      notComplete hf [1, 2, 4, 5] rfl
        ⟨⟨Classical.byContradiction (fun m ↦ no (c3 m)),
         Classical.byContradiction (fun m ↦ no (c5 m)),
         Classical.byContradiction (fun m ↦ no (c6 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c8 m)),
         Classical.byContradiction (fun m ↦ no (c9 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c12 m)),
         trivial⟩,
         trivial,
         trivial⟩
  have split6 (m4 : ¬G.Adj 1 3) : R :=
    fork3
      (fun m3 ↦ split0 m3 m4)
      (fun m5 ↦ split4 m4 m5)
      (fun m6 ↦ split5 m4 m6)
      (fun m8 ↦ win82 m4 m8)
      (fun m9 ↦ win81 m4 m9)
      (fun m12 ↦ win80 m4 m12)
  have split7 (m3 : ¬G.Adj 1 2) (m7 : ¬G.Adj 2 3) : R :=
    fork4
      (fun m4 ↦ win56 m3 m4 m7)
      (fun m5 ↦ win79 m5 m7)
      (fun m6 ↦ win78 m6 m7)
      (fun m10 ↦ win85 m3 m10)
      (fun m11 ↦ win84 m3 m11)
      (fun m12 ↦ win77 m7 m12)
  have split8 (m7 : ¬G.Adj 2 3) (m8 : ¬G.Adj 2 4) : R :=
    fork4
      (fun m4 ↦ win82 m4 m8)
      (fun m5 ↦ win79 m5 m7)
      (fun m6 ↦ win78 m6 m7)
      (fun m10 ↦ win47 m7 m8 m10)
      (fun m11 ↦ win46 m7 m8 m11)
      (fun m12 ↦ win77 m7 m12)
  have split9 (m7 : ¬G.Adj 2 3) (m9 : ¬G.Adj 2 5) : R :=
    fork4
      (fun m4 ↦ win81 m4 m9)
      (fun m5 ↦ win79 m5 m7)
      (fun m6 ↦ win78 m6 m7)
      (fun m10 ↦ win45 m7 m9 m10)
      (fun m11 ↦ win44 m7 m9 m11)
      (fun m12 ↦ win77 m7 m12)
  have split10 (m7 : ¬G.Adj 2 3) : R :=
    fork3
      (fun m3 ↦ split7 m3 m7)
      (fun m5 ↦ win79 m5 m7)
      (fun m6 ↦ win78 m6 m7)
      (fun m8 ↦ split8 m7 m8)
      (fun m9 ↦ split9 m7 m9)
      (fun m12 ↦ win77 m7 m12)
  have fork0
      (c0 : (¬G.Adj 0 1) → R)
      (c1 : (¬G.Adj 0 2) → R)
      (c2 : (¬G.Adj 0 3) → R)
      (c3 : (¬G.Adj 1 2) → R)
      (c4 : (¬G.Adj 1 3) → R)
      (c7 : (¬G.Adj 2 3) → R)
      : R :=
    Classical.byContradiction fun no ↦
      notComplete hf [0, 1, 2, 3] rfl
        ⟨⟨Classical.byContradiction (fun m ↦ no (c0 m)),
         Classical.byContradiction (fun m ↦ no (c1 m)),
         Classical.byContradiction (fun m ↦ no (c2 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c3 m)),
         Classical.byContradiction (fun m ↦ no (c4 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c7 m)),
         trivial⟩,
         trivial,
         trivial⟩
  have split11 : R :=
    fork0
      (fun m0 ↦ bad0 m0)
      (fun m1 ↦ bad1 m1)
      (fun m2 ↦ bad2 m2)
      (fun m3 ↦ split3 m3)
      (fun m4 ↦ split6 m4)
      (fun m7 ↦ split10 m7)
  split11

-- B132.lean, upper_132_5. The original constraint splits and contradictions follow.
theorem lift_132_5 (G : SimpleGraph (Fin 6)) (h : Layered G 0 l132) (hf : G.CliqueFree 5) :
    ∃ E ∈ entries rows_132_5, G ≤ graph E :=
  let R := ∃ E ∈ entries rows_132_5, G ≤ graph E
  have hu := band_132 G h
  have win124 (m12 : ¬G.Adj 4 5) : R :=
    ⟨g124, List.mem_of_getElem? (i := 0) rfl, mask hu g124 [(4,5)] rfl ⟨m12,trivial⟩⟩
  have win125 (m11 : ¬G.Adj 3 5) : R :=
    ⟨g125, List.mem_of_getElem? (i := 1) rfl, mask hu g125 [(3,5)] rfl ⟨m11,trivial⟩⟩
  have win126 (m10 : ¬G.Adj 3 4) : R :=
    ⟨g126, List.mem_of_getElem? (i := 2) rfl, mask hu g126 [(3,4)] rfl ⟨m10,trivial⟩⟩
  have win127 (m9 : ¬G.Adj 2 5) : R :=
    ⟨g127, List.mem_of_getElem? (i := 3) rfl, mask hu g127 [(2,5)] rfl ⟨m9,trivial⟩⟩
  have win128 (m8 : ¬G.Adj 2 4) : R :=
    ⟨g128, List.mem_of_getElem? (i := 4) rfl, mask hu g128 [(2,4)] rfl ⟨m8,trivial⟩⟩
  have win129 (m7 : ¬G.Adj 2 3) : R :=
    ⟨g129, List.mem_of_getElem? (i := 5) rfl, mask hu g129 [(2,3)] rfl ⟨m7,trivial⟩⟩
  have win130 (m6 : ¬G.Adj 1 5) : R :=
    ⟨g130, List.mem_of_getElem? (i := 6) rfl, mask hu g130 [(1,5)] rfl ⟨m6,trivial⟩⟩
  have win131 (m5 : ¬G.Adj 1 4) : R :=
    ⟨g131, List.mem_of_getElem? (i := 7) rfl, mask hu g131 [(1,4)] rfl ⟨m5,trivial⟩⟩
  have win132 (m4 : ¬G.Adj 1 3) : R :=
    ⟨g132, List.mem_of_getElem? (i := 8) rfl, mask hu g132 [(1,3)] rfl ⟨m4,trivial⟩⟩
  have win133 (m3 : ¬G.Adj 1 2) : R :=
    ⟨g133, List.mem_of_getElem? (i := 9) rfl, mask hu g133 [(1,2)] rfl ⟨m3,trivial⟩⟩
  have fork0
      (c3 : (¬G.Adj 1 2) → R)
      (c4 : (¬G.Adj 1 3) → R)
      (c5 : (¬G.Adj 1 4) → R)
      (c6 : (¬G.Adj 1 5) → R)
      (c7 : (¬G.Adj 2 3) → R)
      (c8 : (¬G.Adj 2 4) → R)
      (c9 : (¬G.Adj 2 5) → R)
      (c10 : (¬G.Adj 3 4) → R)
      (c11 : (¬G.Adj 3 5) → R)
      (c12 : (¬G.Adj 4 5) → R)
      : R :=
    Classical.byContradiction fun no ↦
      notComplete hf [1, 2, 3, 4, 5] rfl
        ⟨⟨Classical.byContradiction (fun m ↦ no (c3 m)),
         Classical.byContradiction (fun m ↦ no (c4 m)),
         Classical.byContradiction (fun m ↦ no (c5 m)),
         Classical.byContradiction (fun m ↦ no (c6 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c7 m)),
         Classical.byContradiction (fun m ↦ no (c8 m)),
         Classical.byContradiction (fun m ↦ no (c9 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c10 m)),
         Classical.byContradiction (fun m ↦ no (c11 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c12 m)),
         trivial⟩,
         trivial,
         trivial⟩
  have split0 : R :=
    fork0
      (fun m3 ↦ win133 m3)
      (fun m4 ↦ win132 m4)
      (fun m5 ↦ win131 m5)
      (fun m6 ↦ win130 m6)
      (fun m7 ↦ win129 m7)
      (fun m8 ↦ win128 m8)
      (fun m9 ↦ win127 m9)
      (fun m10 ↦ win126 m10)
      (fun m11 ↦ win125 m11)
      (fun m12 ↦ win124 m12)
  split0

-- B132.lean, upper_132_6. The original constraint splits and contradictions follow.
theorem lift_132_6 (G : SimpleGraph (Fin 6)) (h : Layered G 0 l132) :
    ∃ E ∈ entries rows_132_6, G ≤ graph E :=
  let R := ∃ E ∈ entries rows_132_6, G ≤ graph E
  have hu := band_132 G h
  have win186 : R :=
    ⟨g186, List.mem_of_getElem? (i := 0) rfl, mask hu g186 [] rfl trivial⟩
  win186

-- B1231.lean, upper_1231_4. The original constraint splits and contradictions follow.
theorem lift_1231_4 (G : SimpleGraph (Fin 7)) (h : Layered G 0 l1231) (hf : G.CliqueFree 4) :
    ∃ E ∈ entries rows_1231_4, G ≤ graph E :=
  let R := ∃ E ∈ entries rows_1231_4, G ≤ graph E
  have hu := band_1231 G h
  have bad2 (m3 : ¬G.Adj 1 3) (m6 : ¬G.Adj 2 3) : R :=
    (noPrev h 3 (of_decide_eq_true rfl) [(1,3),(2,3)]
      (of_decide_eq_true rfl) ⟨m3,m6,trivial⟩).elim
  have bad3 (m4 : ¬G.Adj 1 4) (m7 : ¬G.Adj 2 4) : R :=
    (noPrev h 4 (of_decide_eq_true rfl) [(1,4),(2,4)]
      (of_decide_eq_true rfl) ⟨m4,m7,trivial⟩).elim
  have bad4 (m5 : ¬G.Adj 1 5) (m8 : ¬G.Adj 2 5) : R :=
    (noPrev h 5 (of_decide_eq_true rfl) [(1,5),(2,5)]
      (of_decide_eq_true rfl) ⟨m5,m8,trivial⟩).elim
  have win148 (m9 : ¬G.Adj 3 4) (m10 : ¬G.Adj 3 5) (m12 : ¬G.Adj 4 5) : R :=
    ⟨g148, List.mem_of_getElem? (i := 0) rfl, mask hu g148 [(3,4),(3,5),(4,5)] rfl ⟨m9,m10,m12,trivial⟩⟩
  have win149 (m7 : ¬G.Adj 2 4) (m8 : ¬G.Adj 2 5) (m12 : ¬G.Adj 4 5) : R :=
    ⟨g149, List.mem_of_getElem? (i := 1) rfl, mask hu g149 [(2,4),(2,5),(4,5)] rfl ⟨m7,m8,m12,trivial⟩⟩
  have win150 (m6 : ¬G.Adj 2 3) (m8 : ¬G.Adj 2 5) (m10 : ¬G.Adj 3 5) : R :=
    ⟨g150, List.mem_of_getElem? (i := 2) rfl, mask hu g150 [(2,3),(2,5),(3,5)] rfl ⟨m6,m8,m10,trivial⟩⟩
  have win151 (m6 : ¬G.Adj 2 3) (m7 : ¬G.Adj 2 4) (m9 : ¬G.Adj 3 4) : R :=
    ⟨g151, List.mem_of_getElem? (i := 3) rfl, mask hu g151 [(2,3),(2,4),(3,4)] rfl ⟨m6,m7,m9,trivial⟩⟩
  have win153 (m5 : ¬G.Adj 1 5) (m7 : ¬G.Adj 2 4) (m14 : ¬G.Adj 5 6) : R :=
    ⟨g153, List.mem_of_getElem? (i := 4) rfl, mask hu g153 [(1,5),(2,4),(5,6)] rfl ⟨m5,m7,m14,trivial⟩⟩
  have win154 (m5 : ¬G.Adj 1 5) (m7 : ¬G.Adj 2 4) (m13 : ¬G.Adj 4 6) : R :=
    ⟨g154, List.mem_of_getElem? (i := 5) rfl, mask hu g154 [(1,5),(2,4),(4,6)] rfl ⟨m5,m7,m13,trivial⟩⟩
  have win155 (m5 : ¬G.Adj 1 5) (m7 : ¬G.Adj 2 4) (m12 : ¬G.Adj 4 5) : R :=
    ⟨g155, List.mem_of_getElem? (i := 6) rfl, mask hu g155 [(1,5),(2,4),(4,5)] rfl ⟨m5,m7,m12,trivial⟩⟩
  have win156 (m5 : ¬G.Adj 1 5) (m7 : ¬G.Adj 2 4) (m11 : ¬G.Adj 3 6) : R :=
    ⟨g156, List.mem_of_getElem? (i := 7) rfl, mask hu g156 [(1,5),(2,4),(3,6)] rfl ⟨m5,m7,m11,trivial⟩⟩
  have win157 (m5 : ¬G.Adj 1 5) (m6 : ¬G.Adj 2 3) (m14 : ¬G.Adj 5 6) : R :=
    ⟨g157, List.mem_of_getElem? (i := 8) rfl, mask hu g157 [(1,5),(2,3),(5,6)] rfl ⟨m5,m6,m14,trivial⟩⟩
  have win158 (m5 : ¬G.Adj 1 5) (m6 : ¬G.Adj 2 3) (m13 : ¬G.Adj 4 6) : R :=
    ⟨g158, List.mem_of_getElem? (i := 9) rfl, mask hu g158 [(1,5),(2,3),(4,6)] rfl ⟨m5,m6,m13,trivial⟩⟩
  have win159 (m5 : ¬G.Adj 1 5) (m6 : ¬G.Adj 2 3) (m11 : ¬G.Adj 3 6) : R :=
    ⟨g159, List.mem_of_getElem? (i := 10) rfl, mask hu g159 [(1,5),(2,3),(3,6)] rfl ⟨m5,m6,m11,trivial⟩⟩
  have win160 (m5 : ¬G.Adj 1 5) (m6 : ¬G.Adj 2 3) (m10 : ¬G.Adj 3 5) : R :=
    ⟨g160, List.mem_of_getElem? (i := 11) rfl, mask hu g160 [(1,5),(2,3),(3,5)] rfl ⟨m5,m6,m10,trivial⟩⟩
  have win161 (m4 : ¬G.Adj 1 4) (m8 : ¬G.Adj 2 5) (m14 : ¬G.Adj 5 6) : R :=
    ⟨g161, List.mem_of_getElem? (i := 12) rfl, mask hu g161 [(1,4),(2,5),(5,6)] rfl ⟨m4,m8,m14,trivial⟩⟩
  have win162 (m4 : ¬G.Adj 1 4) (m8 : ¬G.Adj 2 5) (m13 : ¬G.Adj 4 6) : R :=
    ⟨g162, List.mem_of_getElem? (i := 13) rfl, mask hu g162 [(1,4),(2,5),(4,6)] rfl ⟨m4,m8,m13,trivial⟩⟩
  have win163 (m4 : ¬G.Adj 1 4) (m8 : ¬G.Adj 2 5) (m12 : ¬G.Adj 4 5) : R :=
    ⟨g163, List.mem_of_getElem? (i := 14) rfl, mask hu g163 [(1,4),(2,5),(4,5)] rfl ⟨m4,m8,m12,trivial⟩⟩
  have win164 (m4 : ¬G.Adj 1 4) (m8 : ¬G.Adj 2 5) (m11 : ¬G.Adj 3 6) : R :=
    ⟨g164, List.mem_of_getElem? (i := 15) rfl, mask hu g164 [(1,4),(2,5),(3,6)] rfl ⟨m4,m8,m11,trivial⟩⟩
  have win165 (m4 : ¬G.Adj 1 4) (m6 : ¬G.Adj 2 3) (m14 : ¬G.Adj 5 6) : R :=
    ⟨g165, List.mem_of_getElem? (i := 16) rfl, mask hu g165 [(1,4),(2,3),(5,6)] rfl ⟨m4,m6,m14,trivial⟩⟩
  have win166 (m4 : ¬G.Adj 1 4) (m6 : ¬G.Adj 2 3) (m13 : ¬G.Adj 4 6) : R :=
    ⟨g166, List.mem_of_getElem? (i := 17) rfl, mask hu g166 [(1,4),(2,3),(4,6)] rfl ⟨m4,m6,m13,trivial⟩⟩
  have win167 (m4 : ¬G.Adj 1 4) (m6 : ¬G.Adj 2 3) (m11 : ¬G.Adj 3 6) : R :=
    ⟨g167, List.mem_of_getElem? (i := 18) rfl, mask hu g167 [(1,4),(2,3),(3,6)] rfl ⟨m4,m6,m11,trivial⟩⟩
  have win168 (m4 : ¬G.Adj 1 4) (m6 : ¬G.Adj 2 3) (m9 : ¬G.Adj 3 4) : R :=
    ⟨g168, List.mem_of_getElem? (i := 19) rfl, mask hu g168 [(1,4),(2,3),(3,4)] rfl ⟨m4,m6,m9,trivial⟩⟩
  have win169 (m4 : ¬G.Adj 1 4) (m5 : ¬G.Adj 1 5) (m12 : ¬G.Adj 4 5) : R :=
    ⟨g169, List.mem_of_getElem? (i := 20) rfl, mask hu g169 [(1,4),(1,5),(4,5)] rfl ⟨m4,m5,m12,trivial⟩⟩
  have win170 (m3 : ¬G.Adj 1 3) (m8 : ¬G.Adj 2 5) (m14 : ¬G.Adj 5 6) : R :=
    ⟨g170, List.mem_of_getElem? (i := 21) rfl, mask hu g170 [(1,3),(2,5),(5,6)] rfl ⟨m3,m8,m14,trivial⟩⟩
  have win171 (m3 : ¬G.Adj 1 3) (m8 : ¬G.Adj 2 5) (m13 : ¬G.Adj 4 6) : R :=
    ⟨g171, List.mem_of_getElem? (i := 22) rfl, mask hu g171 [(1,3),(2,5),(4,6)] rfl ⟨m3,m8,m13,trivial⟩⟩
  have win172 (m3 : ¬G.Adj 1 3) (m8 : ¬G.Adj 2 5) (m11 : ¬G.Adj 3 6) : R :=
    ⟨g172, List.mem_of_getElem? (i := 23) rfl, mask hu g172 [(1,3),(2,5),(3,6)] rfl ⟨m3,m8,m11,trivial⟩⟩
  have win173 (m3 : ¬G.Adj 1 3) (m8 : ¬G.Adj 2 5) (m10 : ¬G.Adj 3 5) : R :=
    ⟨g173, List.mem_of_getElem? (i := 24) rfl, mask hu g173 [(1,3),(2,5),(3,5)] rfl ⟨m3,m8,m10,trivial⟩⟩
  have win174 (m3 : ¬G.Adj 1 3) (m7 : ¬G.Adj 2 4) (m14 : ¬G.Adj 5 6) : R :=
    ⟨g174, List.mem_of_getElem? (i := 25) rfl, mask hu g174 [(1,3),(2,4),(5,6)] rfl ⟨m3,m7,m14,trivial⟩⟩
  have win175 (m3 : ¬G.Adj 1 3) (m7 : ¬G.Adj 2 4) (m13 : ¬G.Adj 4 6) : R :=
    ⟨g175, List.mem_of_getElem? (i := 26) rfl, mask hu g175 [(1,3),(2,4),(4,6)] rfl ⟨m3,m7,m13,trivial⟩⟩
  have win176 (m3 : ¬G.Adj 1 3) (m7 : ¬G.Adj 2 4) (m11 : ¬G.Adj 3 6) : R :=
    ⟨g176, List.mem_of_getElem? (i := 27) rfl, mask hu g176 [(1,3),(2,4),(3,6)] rfl ⟨m3,m7,m11,trivial⟩⟩
  have win177 (m3 : ¬G.Adj 1 3) (m7 : ¬G.Adj 2 4) (m9 : ¬G.Adj 3 4) : R :=
    ⟨g177, List.mem_of_getElem? (i := 28) rfl, mask hu g177 [(1,3),(2,4),(3,4)] rfl ⟨m3,m7,m9,trivial⟩⟩
  have win178 (m3 : ¬G.Adj 1 3) (m5 : ¬G.Adj 1 5) (m10 : ¬G.Adj 3 5) : R :=
    ⟨g178, List.mem_of_getElem? (i := 29) rfl, mask hu g178 [(1,3),(1,5),(3,5)] rfl ⟨m3,m5,m10,trivial⟩⟩
  have win179 (m3 : ¬G.Adj 1 3) (m4 : ¬G.Adj 1 4) (m9 : ¬G.Adj 3 4) : R :=
    ⟨g179, List.mem_of_getElem? (i := 30) rfl, mask hu g179 [(1,3),(1,4),(3,4)] rfl ⟨m3,m4,m9,trivial⟩⟩
  have win196 (m8 : ¬G.Adj 2 5) (m9 : ¬G.Adj 3 4) : R :=
    ⟨g196, List.mem_of_getElem? (i := 31) rfl, mask hu g196 [(2,5),(3,4)] rfl ⟨m8,m9,trivial⟩⟩
  have win197 (m7 : ¬G.Adj 2 4) (m10 : ¬G.Adj 3 5) : R :=
    ⟨g197, List.mem_of_getElem? (i := 32) rfl, mask hu g197 [(2,4),(3,5)] rfl ⟨m7,m10,trivial⟩⟩
  have win198 (m6 : ¬G.Adj 2 3) (m12 : ¬G.Adj 4 5) : R :=
    ⟨g198, List.mem_of_getElem? (i := 33) rfl, mask hu g198 [(2,3),(4,5)] rfl ⟨m6,m12,trivial⟩⟩
  have win199 (m5 : ¬G.Adj 1 5) (m9 : ¬G.Adj 3 4) : R :=
    ⟨g199, List.mem_of_getElem? (i := 34) rfl, mask hu g199 [(1,5),(3,4)] rfl ⟨m5,m9,trivial⟩⟩
  have win201 (m4 : ¬G.Adj 1 4) (m10 : ¬G.Adj 3 5) : R :=
    ⟨g201, List.mem_of_getElem? (i := 35) rfl, mask hu g201 [(1,4),(3,5)] rfl ⟨m4,m10,trivial⟩⟩
  have win202 (m3 : ¬G.Adj 1 3) (m12 : ¬G.Adj 4 5) : R :=
    ⟨g202, List.mem_of_getElem? (i := 36) rfl, mask hu g202 [(1,3),(4,5)] rfl ⟨m3,m12,trivial⟩⟩
  have win203 (m2 : ¬G.Adj 1 2) (m12 : ¬G.Adj 4 5) : R :=
    ⟨g203, List.mem_of_getElem? (i := 37) rfl, mask hu g203 [(1,2),(4,5)] rfl ⟨m2,m12,trivial⟩⟩
  have win204 (m2 : ¬G.Adj 1 2) (m10 : ¬G.Adj 3 5) : R :=
    ⟨g204, List.mem_of_getElem? (i := 38) rfl, mask hu g204 [(1,2),(3,5)] rfl ⟨m2,m10,trivial⟩⟩
  have win205 (m2 : ¬G.Adj 1 2) (m9 : ¬G.Adj 3 4) : R :=
    ⟨g205, List.mem_of_getElem? (i := 39) rfl, mask hu g205 [(1,2),(3,4)] rfl ⟨m2,m9,trivial⟩⟩
  have fork5
      (c9 : (¬G.Adj 3 4) → R)
      (c10 : (¬G.Adj 3 5) → R)
      (c11 : (¬G.Adj 3 6) → R)
      (c12 : (¬G.Adj 4 5) → R)
      (c13 : (¬G.Adj 4 6) → R)
      (c14 : (¬G.Adj 5 6) → R)
      : R :=
    Classical.byContradiction fun no ↦
      notComplete hf [3, 4, 5, 6] rfl
        ⟨⟨Classical.byContradiction (fun m ↦ no (c9 m)),
         Classical.byContradiction (fun m ↦ no (c10 m)),
         Classical.byContradiction (fun m ↦ no (c11 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c12 m)),
         Classical.byContradiction (fun m ↦ no (c13 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c14 m)),
         trivial⟩,
         trivial,
         trivial⟩
  have split0 (m3 : ¬G.Adj 1 3) (m7 : ¬G.Adj 2 4) : R :=
    fork5
      (fun m9 ↦ win177 m3 m7 m9)
      (fun m10 ↦ win197 m7 m10)
      (fun m11 ↦ win176 m3 m7 m11)
      (fun m12 ↦ win202 m3 m12)
      (fun m13 ↦ win175 m3 m7 m13)
      (fun m14 ↦ win174 m3 m7 m14)
  have split1 (m3 : ¬G.Adj 1 3) (m8 : ¬G.Adj 2 5) : R :=
    fork5
      (fun m9 ↦ win196 m8 m9)
      (fun m10 ↦ win173 m3 m8 m10)
      (fun m11 ↦ win172 m3 m8 m11)
      (fun m12 ↦ win202 m3 m12)
      (fun m13 ↦ win171 m3 m8 m13)
      (fun m14 ↦ win170 m3 m8 m14)
  have fork4
      (c6 : (¬G.Adj 2 3) → R)
      (c7 : (¬G.Adj 2 4) → R)
      (c8 : (¬G.Adj 2 5) → R)
      (c9 : (¬G.Adj 3 4) → R)
      (c10 : (¬G.Adj 3 5) → R)
      (c12 : (¬G.Adj 4 5) → R)
      : R :=
    Classical.byContradiction fun no ↦
      notComplete hf [2, 3, 4, 5] rfl
        ⟨⟨Classical.byContradiction (fun m ↦ no (c6 m)),
         Classical.byContradiction (fun m ↦ no (c7 m)),
         Classical.byContradiction (fun m ↦ no (c8 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c9 m)),
         Classical.byContradiction (fun m ↦ no (c10 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c12 m)),
         trivial⟩,
         trivial,
         trivial⟩
  have split2 (m2 : ¬G.Adj 1 2) (m3 : ¬G.Adj 1 3) : R :=
    fork4
      (fun m6 ↦ bad2 m3 m6)
      (fun m7 ↦ split0 m3 m7)
      (fun m8 ↦ split1 m3 m8)
      (fun m9 ↦ win205 m2 m9)
      (fun m10 ↦ win204 m2 m10)
      (fun m12 ↦ win202 m3 m12)
  have split3 (m4 : ¬G.Adj 1 4) (m6 : ¬G.Adj 2 3) : R :=
    fork5
      (fun m9 ↦ win168 m4 m6 m9)
      (fun m10 ↦ win201 m4 m10)
      (fun m11 ↦ win167 m4 m6 m11)
      (fun m12 ↦ win198 m6 m12)
      (fun m13 ↦ win166 m4 m6 m13)
      (fun m14 ↦ win165 m4 m6 m14)
  have split4 (m4 : ¬G.Adj 1 4) (m8 : ¬G.Adj 2 5) : R :=
    fork5
      (fun m9 ↦ win196 m8 m9)
      (fun m10 ↦ win201 m4 m10)
      (fun m11 ↦ win164 m4 m8 m11)
      (fun m12 ↦ win163 m4 m8 m12)
      (fun m13 ↦ win162 m4 m8 m13)
      (fun m14 ↦ win161 m4 m8 m14)
  have split5 (m2 : ¬G.Adj 1 2) (m4 : ¬G.Adj 1 4) : R :=
    fork4
      (fun m6 ↦ split3 m4 m6)
      (fun m7 ↦ bad3 m4 m7)
      (fun m8 ↦ split4 m4 m8)
      (fun m9 ↦ win205 m2 m9)
      (fun m10 ↦ win201 m4 m10)
      (fun m12 ↦ win203 m2 m12)
  have split6 (m5 : ¬G.Adj 1 5) (m6 : ¬G.Adj 2 3) : R :=
    fork5
      (fun m9 ↦ win199 m5 m9)
      (fun m10 ↦ win160 m5 m6 m10)
      (fun m11 ↦ win159 m5 m6 m11)
      (fun m12 ↦ win198 m6 m12)
      (fun m13 ↦ win158 m5 m6 m13)
      (fun m14 ↦ win157 m5 m6 m14)
  have split7 (m5 : ¬G.Adj 1 5) (m7 : ¬G.Adj 2 4) : R :=
    fork5
      (fun m9 ↦ win199 m5 m9)
      (fun m10 ↦ win197 m7 m10)
      (fun m11 ↦ win156 m5 m7 m11)
      (fun m12 ↦ win155 m5 m7 m12)
      (fun m13 ↦ win154 m5 m7 m13)
      (fun m14 ↦ win153 m5 m7 m14)
  have split8 (m2 : ¬G.Adj 1 2) (m5 : ¬G.Adj 1 5) : R :=
    fork4
      (fun m6 ↦ split6 m5 m6)
      (fun m7 ↦ split7 m5 m7)
      (fun m8 ↦ bad4 m5 m8)
      (fun m9 ↦ win199 m5 m9)
      (fun m10 ↦ win204 m2 m10)
      (fun m12 ↦ win203 m2 m12)
  have fork3
      (c3 : (¬G.Adj 1 3) → R)
      (c4 : (¬G.Adj 1 4) → R)
      (c5 : (¬G.Adj 1 5) → R)
      (c9 : (¬G.Adj 3 4) → R)
      (c10 : (¬G.Adj 3 5) → R)
      (c12 : (¬G.Adj 4 5) → R)
      : R :=
    Classical.byContradiction fun no ↦
      notComplete hf [1, 3, 4, 5] rfl
        ⟨⟨Classical.byContradiction (fun m ↦ no (c3 m)),
         Classical.byContradiction (fun m ↦ no (c4 m)),
         Classical.byContradiction (fun m ↦ no (c5 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c9 m)),
         Classical.byContradiction (fun m ↦ no (c10 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c12 m)),
         trivial⟩,
         trivial,
         trivial⟩
  have split9 (m2 : ¬G.Adj 1 2) : R :=
    fork3
      (fun m3 ↦ split2 m2 m3)
      (fun m4 ↦ split5 m2 m4)
      (fun m5 ↦ split8 m2 m5)
      (fun m9 ↦ win205 m2 m9)
      (fun m10 ↦ win204 m2 m10)
      (fun m12 ↦ win203 m2 m12)
  have split10 (m3 : ¬G.Adj 1 3) (m4 : ¬G.Adj 1 4) (m8 : ¬G.Adj 2 5) : R :=
    fork5
      (fun m9 ↦ win196 m8 m9)
      (fun m10 ↦ win173 m3 m8 m10)
      (fun m11 ↦ win164 m4 m8 m11)
      (fun m12 ↦ win163 m4 m8 m12)
      (fun m13 ↦ win162 m4 m8 m13)
      (fun m14 ↦ win161 m4 m8 m14)
  have split11 (m3 : ¬G.Adj 1 3) (m4 : ¬G.Adj 1 4) : R :=
    fork4
      (fun m6 ↦ bad2 m3 m6)
      (fun m7 ↦ bad3 m4 m7)
      (fun m8 ↦ split10 m3 m4 m8)
      (fun m9 ↦ win179 m3 m4 m9)
      (fun m10 ↦ win201 m4 m10)
      (fun m12 ↦ win202 m3 m12)
  have split12 (m3 : ¬G.Adj 1 3) (m5 : ¬G.Adj 1 5) (m7 : ¬G.Adj 2 4) : R :=
    fork5
      (fun m9 ↦ win177 m3 m7 m9)
      (fun m10 ↦ win197 m7 m10)
      (fun m11 ↦ win156 m5 m7 m11)
      (fun m12 ↦ win155 m5 m7 m12)
      (fun m13 ↦ win154 m5 m7 m13)
      (fun m14 ↦ win153 m5 m7 m14)
  have split13 (m3 : ¬G.Adj 1 3) (m5 : ¬G.Adj 1 5) : R :=
    fork4
      (fun m6 ↦ bad2 m3 m6)
      (fun m7 ↦ split12 m3 m5 m7)
      (fun m8 ↦ bad4 m5 m8)
      (fun m9 ↦ win199 m5 m9)
      (fun m10 ↦ win178 m3 m5 m10)
      (fun m12 ↦ win202 m3 m12)
  have fork2
      (c2 : (¬G.Adj 1 2) → R)
      (c4 : (¬G.Adj 1 4) → R)
      (c5 : (¬G.Adj 1 5) → R)
      (c7 : (¬G.Adj 2 4) → R)
      (c8 : (¬G.Adj 2 5) → R)
      (c12 : (¬G.Adj 4 5) → R)
      : R :=
    Classical.byContradiction fun no ↦
      notComplete hf [1, 2, 4, 5] rfl
        ⟨⟨Classical.byContradiction (fun m ↦ no (c2 m)),
         Classical.byContradiction (fun m ↦ no (c4 m)),
         Classical.byContradiction (fun m ↦ no (c5 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c7 m)),
         Classical.byContradiction (fun m ↦ no (c8 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c12 m)),
         trivial⟩,
         trivial,
         trivial⟩
  have split14 (m3 : ¬G.Adj 1 3) : R :=
    fork2
      (fun m2 ↦ split2 m2 m3)
      (fun m4 ↦ split11 m3 m4)
      (fun m5 ↦ split13 m3 m5)
      (fun m7 ↦ split0 m3 m7)
      (fun m8 ↦ split1 m3 m8)
      (fun m12 ↦ win202 m3 m12)
  have split15 (m4 : ¬G.Adj 1 4) (m5 : ¬G.Adj 1 5) (m6 : ¬G.Adj 2 3) : R :=
    fork5
      (fun m9 ↦ win168 m4 m6 m9)
      (fun m10 ↦ win160 m5 m6 m10)
      (fun m11 ↦ win159 m5 m6 m11)
      (fun m12 ↦ win198 m6 m12)
      (fun m13 ↦ win158 m5 m6 m13)
      (fun m14 ↦ win157 m5 m6 m14)
  have split16 (m4 : ¬G.Adj 1 4) (m5 : ¬G.Adj 1 5) : R :=
    fork4
      (fun m6 ↦ split15 m4 m5 m6)
      (fun m7 ↦ bad3 m4 m7)
      (fun m8 ↦ bad4 m5 m8)
      (fun m9 ↦ win199 m5 m9)
      (fun m10 ↦ win201 m4 m10)
      (fun m12 ↦ win169 m4 m5 m12)
  have fork1
      (c2 : (¬G.Adj 1 2) → R)
      (c3 : (¬G.Adj 1 3) → R)
      (c5 : (¬G.Adj 1 5) → R)
      (c6 : (¬G.Adj 2 3) → R)
      (c8 : (¬G.Adj 2 5) → R)
      (c10 : (¬G.Adj 3 5) → R)
      : R :=
    Classical.byContradiction fun no ↦
      notComplete hf [1, 2, 3, 5] rfl
        ⟨⟨Classical.byContradiction (fun m ↦ no (c2 m)),
         Classical.byContradiction (fun m ↦ no (c3 m)),
         Classical.byContradiction (fun m ↦ no (c5 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c6 m)),
         Classical.byContradiction (fun m ↦ no (c8 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c10 m)),
         trivial⟩,
         trivial,
         trivial⟩
  have split17 (m4 : ¬G.Adj 1 4) : R :=
    fork1
      (fun m2 ↦ split5 m2 m4)
      (fun m3 ↦ split11 m3 m4)
      (fun m5 ↦ split16 m4 m5)
      (fun m6 ↦ split3 m4 m6)
      (fun m8 ↦ split4 m4 m8)
      (fun m10 ↦ win201 m4 m10)
  have split18 (m2 : ¬G.Adj 1 2) (m6 : ¬G.Adj 2 3) : R :=
    fork3
      (fun m3 ↦ bad2 m3 m6)
      (fun m4 ↦ split3 m4 m6)
      (fun m5 ↦ split6 m5 m6)
      (fun m9 ↦ win205 m2 m9)
      (fun m10 ↦ win204 m2 m10)
      (fun m12 ↦ win198 m6 m12)
  have split19 (m5 : ¬G.Adj 1 5) (m6 : ¬G.Adj 2 3) (m7 : ¬G.Adj 2 4) : R :=
    fork5
      (fun m9 ↦ win151 m6 m7 m9)
      (fun m10 ↦ win197 m7 m10)
      (fun m11 ↦ win156 m5 m7 m11)
      (fun m12 ↦ win155 m5 m7 m12)
      (fun m13 ↦ win154 m5 m7 m13)
      (fun m14 ↦ win153 m5 m7 m14)
  have split20 (m6 : ¬G.Adj 2 3) (m7 : ¬G.Adj 2 4) : R :=
    fork3
      (fun m3 ↦ bad2 m3 m6)
      (fun m4 ↦ bad3 m4 m7)
      (fun m5 ↦ split19 m5 m6 m7)
      (fun m9 ↦ win151 m6 m7 m9)
      (fun m10 ↦ win197 m7 m10)
      (fun m12 ↦ win198 m6 m12)
  have split21 (m4 : ¬G.Adj 1 4) (m6 : ¬G.Adj 2 3) (m8 : ¬G.Adj 2 5) : R :=
    fork5
      (fun m9 ↦ win196 m8 m9)
      (fun m10 ↦ win150 m6 m8 m10)
      (fun m11 ↦ win164 m4 m8 m11)
      (fun m12 ↦ win163 m4 m8 m12)
      (fun m13 ↦ win162 m4 m8 m13)
      (fun m14 ↦ win161 m4 m8 m14)
  have split22 (m6 : ¬G.Adj 2 3) (m8 : ¬G.Adj 2 5) : R :=
    fork3
      (fun m3 ↦ bad2 m3 m6)
      (fun m4 ↦ split21 m4 m6 m8)
      (fun m5 ↦ bad4 m5 m8)
      (fun m9 ↦ win196 m8 m9)
      (fun m10 ↦ win150 m6 m8 m10)
      (fun m12 ↦ win198 m6 m12)
  have split23 (m6 : ¬G.Adj 2 3) : R :=
    fork2
      (fun m2 ↦ split18 m2 m6)
      (fun m4 ↦ split3 m4 m6)
      (fun m5 ↦ split6 m5 m6)
      (fun m7 ↦ split20 m6 m7)
      (fun m8 ↦ split22 m6 m8)
      (fun m12 ↦ win198 m6 m12)
  have split24 (m2 : ¬G.Adj 1 2) (m7 : ¬G.Adj 2 4) : R :=
    fork3
      (fun m3 ↦ split0 m3 m7)
      (fun m4 ↦ bad3 m4 m7)
      (fun m5 ↦ split7 m5 m7)
      (fun m9 ↦ win205 m2 m9)
      (fun m10 ↦ win197 m7 m10)
      (fun m12 ↦ win203 m2 m12)
  have split25 (m3 : ¬G.Adj 1 3) (m7 : ¬G.Adj 2 4) (m8 : ¬G.Adj 2 5) : R :=
    fork5
      (fun m9 ↦ win196 m8 m9)
      (fun m10 ↦ win173 m3 m8 m10)
      (fun m11 ↦ win172 m3 m8 m11)
      (fun m12 ↦ win149 m7 m8 m12)
      (fun m13 ↦ win171 m3 m8 m13)
      (fun m14 ↦ win170 m3 m8 m14)
  have split26 (m7 : ¬G.Adj 2 4) (m8 : ¬G.Adj 2 5) : R :=
    fork3
      (fun m3 ↦ split25 m3 m7 m8)
      (fun m4 ↦ bad3 m4 m7)
      (fun m5 ↦ bad4 m5 m8)
      (fun m9 ↦ win196 m8 m9)
      (fun m10 ↦ win197 m7 m10)
      (fun m12 ↦ win149 m7 m8 m12)
  have split27 (m7 : ¬G.Adj 2 4) : R :=
    fork1
      (fun m2 ↦ split24 m2 m7)
      (fun m3 ↦ split0 m3 m7)
      (fun m5 ↦ split7 m5 m7)
      (fun m6 ↦ split20 m6 m7)
      (fun m8 ↦ split26 m7 m8)
      (fun m10 ↦ win197 m7 m10)
  have split28 (m3 : ¬G.Adj 1 3) (m9 : ¬G.Adj 3 4) : R :=
    fork2
      (fun m2 ↦ win205 m2 m9)
      (fun m4 ↦ win179 m3 m4 m9)
      (fun m5 ↦ win199 m5 m9)
      (fun m7 ↦ win177 m3 m7 m9)
      (fun m8 ↦ win196 m8 m9)
      (fun m12 ↦ win202 m3 m12)
  have split29 (m6 : ¬G.Adj 2 3) (m9 : ¬G.Adj 3 4) : R :=
    fork2
      (fun m2 ↦ win205 m2 m9)
      (fun m4 ↦ win168 m4 m6 m9)
      (fun m5 ↦ win199 m5 m9)
      (fun m7 ↦ win151 m6 m7 m9)
      (fun m8 ↦ win196 m8 m9)
      (fun m12 ↦ win198 m6 m12)
  have split30 (m9 : ¬G.Adj 3 4) (m10 : ¬G.Adj 3 5) : R :=
    fork2
      (fun m2 ↦ win204 m2 m10)
      (fun m4 ↦ win201 m4 m10)
      (fun m5 ↦ win199 m5 m9)
      (fun m7 ↦ win197 m7 m10)
      (fun m8 ↦ win196 m8 m9)
      (fun m12 ↦ win148 m9 m10 m12)
  have split31 (m9 : ¬G.Adj 3 4) : R :=
    fork1
      (fun m2 ↦ win205 m2 m9)
      (fun m3 ↦ split28 m3 m9)
      (fun m5 ↦ win199 m5 m9)
      (fun m6 ↦ split29 m6 m9)
      (fun m8 ↦ win196 m8 m9)
      (fun m10 ↦ split30 m9 m10)
  have fork0
      (c2 : (¬G.Adj 1 2) → R)
      (c3 : (¬G.Adj 1 3) → R)
      (c4 : (¬G.Adj 1 4) → R)
      (c6 : (¬G.Adj 2 3) → R)
      (c7 : (¬G.Adj 2 4) → R)
      (c9 : (¬G.Adj 3 4) → R)
      : R :=
    Classical.byContradiction fun no ↦
      notComplete hf [1, 2, 3, 4] rfl
        ⟨⟨Classical.byContradiction (fun m ↦ no (c2 m)),
         Classical.byContradiction (fun m ↦ no (c3 m)),
         Classical.byContradiction (fun m ↦ no (c4 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c6 m)),
         Classical.byContradiction (fun m ↦ no (c7 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c9 m)),
         trivial⟩,
         trivial,
         trivial⟩
  have split32 : R :=
    fork0
      (fun m2 ↦ split9 m2)
      (fun m3 ↦ split14 m3)
      (fun m4 ↦ split17 m4)
      (fun m6 ↦ split23 m6)
      (fun m7 ↦ split27 m7)
      (fun m9 ↦ split31 m9)
  split32

-- B1231.lean, upper_1231_5. The original constraint splits and contradictions follow.
theorem lift_1231_5 (G : SimpleGraph (Fin 7)) (h : Layered G 0 l1231) (hf : G.CliqueFree 5) :
    ∃ E ∈ entries rows_1231_5, G ≤ graph E :=
  let R := ∃ E ∈ entries rows_1231_5, G ≤ graph E
  have hu := band_1231 G h
  have win242 (m12 : ¬G.Adj 4 5) : R :=
    ⟨g242, List.mem_of_getElem? (i := 0) rfl, mask hu g242 [(4,5)] rfl ⟨m12,trivial⟩⟩
  have win243 (m10 : ¬G.Adj 3 5) : R :=
    ⟨g243, List.mem_of_getElem? (i := 1) rfl, mask hu g243 [(3,5)] rfl ⟨m10,trivial⟩⟩
  have win244 (m9 : ¬G.Adj 3 4) : R :=
    ⟨g244, List.mem_of_getElem? (i := 2) rfl, mask hu g244 [(3,4)] rfl ⟨m9,trivial⟩⟩
  have win245 (m8 : ¬G.Adj 2 5) : R :=
    ⟨g245, List.mem_of_getElem? (i := 3) rfl, mask hu g245 [(2,5)] rfl ⟨m8,trivial⟩⟩
  have win246 (m7 : ¬G.Adj 2 4) : R :=
    ⟨g246, List.mem_of_getElem? (i := 4) rfl, mask hu g246 [(2,4)] rfl ⟨m7,trivial⟩⟩
  have win247 (m6 : ¬G.Adj 2 3) : R :=
    ⟨g247, List.mem_of_getElem? (i := 5) rfl, mask hu g247 [(2,3)] rfl ⟨m6,trivial⟩⟩
  have win248 (m5 : ¬G.Adj 1 5) : R :=
    ⟨g248, List.mem_of_getElem? (i := 6) rfl, mask hu g248 [(1,5)] rfl ⟨m5,trivial⟩⟩
  have win249 (m4 : ¬G.Adj 1 4) : R :=
    ⟨g249, List.mem_of_getElem? (i := 7) rfl, mask hu g249 [(1,4)] rfl ⟨m4,trivial⟩⟩
  have win250 (m3 : ¬G.Adj 1 3) : R :=
    ⟨g250, List.mem_of_getElem? (i := 8) rfl, mask hu g250 [(1,3)] rfl ⟨m3,trivial⟩⟩
  have win251 (m2 : ¬G.Adj 1 2) : R :=
    ⟨g251, List.mem_of_getElem? (i := 9) rfl, mask hu g251 [(1,2)] rfl ⟨m2,trivial⟩⟩
  have fork0
      (c2 : (¬G.Adj 1 2) → R)
      (c3 : (¬G.Adj 1 3) → R)
      (c4 : (¬G.Adj 1 4) → R)
      (c5 : (¬G.Adj 1 5) → R)
      (c6 : (¬G.Adj 2 3) → R)
      (c7 : (¬G.Adj 2 4) → R)
      (c8 : (¬G.Adj 2 5) → R)
      (c9 : (¬G.Adj 3 4) → R)
      (c10 : (¬G.Adj 3 5) → R)
      (c12 : (¬G.Adj 4 5) → R)
      : R :=
    Classical.byContradiction fun no ↦
      notComplete hf [1, 2, 3, 4, 5] rfl
        ⟨⟨Classical.byContradiction (fun m ↦ no (c2 m)),
         Classical.byContradiction (fun m ↦ no (c3 m)),
         Classical.byContradiction (fun m ↦ no (c4 m)),
         Classical.byContradiction (fun m ↦ no (c5 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c6 m)),
         Classical.byContradiction (fun m ↦ no (c7 m)),
         Classical.byContradiction (fun m ↦ no (c8 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c9 m)),
         Classical.byContradiction (fun m ↦ no (c10 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c12 m)),
         trivial⟩,
         trivial,
         trivial⟩
  have split0 : R :=
    fork0
      (fun m2 ↦ win251 m2)
      (fun m3 ↦ win250 m3)
      (fun m4 ↦ win249 m4)
      (fun m5 ↦ win248 m5)
      (fun m6 ↦ win247 m6)
      (fun m7 ↦ win246 m7)
      (fun m8 ↦ win245 m8)
      (fun m9 ↦ win244 m9)
      (fun m10 ↦ win243 m10)
      (fun m12 ↦ win242 m12)
  split0

-- B1231.lean, upper_1231_6. The original constraint splits and contradictions follow.
theorem lift_1231_6 (G : SimpleGraph (Fin 7)) (h : Layered G 0 l1231) :
    ∃ E ∈ entries rows_1231_6, G ≤ graph E :=
  let R := ∃ E ∈ entries rows_1231_6, G ≤ graph E
  have hu := band_1231 G h
  have win254 : R :=
    ⟨g254, List.mem_of_getElem? (i := 0) rfl, mask hu g254 [] rfl trivial⟩
  win254

-- B1321.lean, upper_1321_4. The original constraint splits and contradictions follow.
theorem lift_1321_4 (G : SimpleGraph (Fin 7)) (h : Layered G 0 l1321) (hf : G.CliqueFree 4) :
    ∃ E ∈ entries rows_1321_4, G ≤ graph E :=
  let R := ∃ E ∈ entries rows_1321_4, G ≤ graph E
  have hu := band_1321 G h
  have bad0 (m0 : ¬G.Adj 0 1) : R :=
    (noPrev h 1 (of_decide_eq_true rfl) [(0,1)]
      (of_decide_eq_true rfl) ⟨m0,trivial⟩).elim
  have bad1 (m1 : ¬G.Adj 0 2) : R :=
    (noPrev h 2 (of_decide_eq_true rfl) [(0,2)]
      (of_decide_eq_true rfl) ⟨m1,trivial⟩).elim
  have bad2 (m2 : ¬G.Adj 0 3) : R :=
    (noPrev h 3 (of_decide_eq_true rfl) [(0,3)]
      (of_decide_eq_true rfl) ⟨m2,trivial⟩).elim
  have win135 (m7 : ¬G.Adj 2 3) (m9 : ¬G.Adj 2 5) (m11 : ¬G.Adj 3 5) : R :=
    ⟨g135, List.mem_of_getElem? (i := 0) rfl, mask hu g135 [(2,3),(2,5),(3,5)] rfl ⟨m7,m9,m11,trivial⟩⟩
  have win136 (m7 : ¬G.Adj 2 3) (m9 : ¬G.Adj 2 5) (m10 : ¬G.Adj 3 4) : R :=
    ⟨g136, List.mem_of_getElem? (i := 1) rfl, mask hu g136 [(2,3),(2,5),(3,4)] rfl ⟨m7,m9,m10,trivial⟩⟩
  have win137 (m7 : ¬G.Adj 2 3) (m8 : ¬G.Adj 2 4) (m11 : ¬G.Adj 3 5) : R :=
    ⟨g137, List.mem_of_getElem? (i := 2) rfl, mask hu g137 [(2,3),(2,4),(3,5)] rfl ⟨m7,m8,m11,trivial⟩⟩
  have win138 (m7 : ¬G.Adj 2 3) (m8 : ¬G.Adj 2 4) (m10 : ¬G.Adj 3 4) : R :=
    ⟨g138, List.mem_of_getElem? (i := 3) rfl, mask hu g138 [(2,3),(2,4),(3,4)] rfl ⟨m7,m8,m10,trivial⟩⟩
  have win139 (m4 : ¬G.Adj 1 3) (m6 : ¬G.Adj 1 5) (m11 : ¬G.Adj 3 5) : R :=
    ⟨g139, List.mem_of_getElem? (i := 4) rfl, mask hu g139 [(1,3),(1,5),(3,5)] rfl ⟨m4,m6,m11,trivial⟩⟩
  have win140 (m4 : ¬G.Adj 1 3) (m6 : ¬G.Adj 1 5) (m10 : ¬G.Adj 3 4) : R :=
    ⟨g140, List.mem_of_getElem? (i := 5) rfl, mask hu g140 [(1,3),(1,5),(3,4)] rfl ⟨m4,m6,m10,trivial⟩⟩
  have win141 (m4 : ¬G.Adj 1 3) (m5 : ¬G.Adj 1 4) (m11 : ¬G.Adj 3 5) : R :=
    ⟨g141, List.mem_of_getElem? (i := 6) rfl, mask hu g141 [(1,3),(1,4),(3,5)] rfl ⟨m4,m5,m11,trivial⟩⟩
  have win142 (m4 : ¬G.Adj 1 3) (m5 : ¬G.Adj 1 4) (m10 : ¬G.Adj 3 4) : R :=
    ⟨g142, List.mem_of_getElem? (i := 7) rfl, mask hu g142 [(1,3),(1,4),(3,4)] rfl ⟨m4,m5,m10,trivial⟩⟩
  have win143 (m3 : ¬G.Adj 1 2) (m6 : ¬G.Adj 1 5) (m9 : ¬G.Adj 2 5) : R :=
    ⟨g143, List.mem_of_getElem? (i := 8) rfl, mask hu g143 [(1,2),(1,5),(2,5)] rfl ⟨m3,m6,m9,trivial⟩⟩
  have win144 (m3 : ¬G.Adj 1 2) (m6 : ¬G.Adj 1 5) (m8 : ¬G.Adj 2 4) : R :=
    ⟨g144, List.mem_of_getElem? (i := 9) rfl, mask hu g144 [(1,2),(1,5),(2,4)] rfl ⟨m3,m6,m8,trivial⟩⟩
  have win145 (m3 : ¬G.Adj 1 2) (m5 : ¬G.Adj 1 4) (m9 : ¬G.Adj 2 5) : R :=
    ⟨g145, List.mem_of_getElem? (i := 10) rfl, mask hu g145 [(1,2),(1,4),(2,5)] rfl ⟨m3,m5,m9,trivial⟩⟩
  have win146 (m3 : ¬G.Adj 1 2) (m5 : ¬G.Adj 1 4) (m8 : ¬G.Adj 2 4) : R :=
    ⟨g146, List.mem_of_getElem? (i := 11) rfl, mask hu g146 [(1,2),(1,4),(2,4)] rfl ⟨m3,m5,m8,trivial⟩⟩
  have win147 (m3 : ¬G.Adj 1 2) (m4 : ¬G.Adj 1 3) (m7 : ¬G.Adj 2 3) : R :=
    ⟨g147, List.mem_of_getElem? (i := 12) rfl, mask hu g147 [(1,2),(1,3),(2,3)] rfl ⟨m3,m4,m7,trivial⟩⟩
  have win187 (m7 : ¬G.Adj 2 3) (m12 : ¬G.Adj 4 5) : R :=
    ⟨g187, List.mem_of_getElem? (i := 13) rfl, mask hu g187 [(2,3),(4,5)] rfl ⟨m7,m12,trivial⟩⟩
  have win188 (m6 : ¬G.Adj 1 5) (m7 : ¬G.Adj 2 3) : R :=
    ⟨g188, List.mem_of_getElem? (i := 14) rfl, mask hu g188 [(1,5),(2,3)] rfl ⟨m6,m7,trivial⟩⟩
  have win189 (m5 : ¬G.Adj 1 4) (m7 : ¬G.Adj 2 3) : R :=
    ⟨g189, List.mem_of_getElem? (i := 15) rfl, mask hu g189 [(1,4),(2,3)] rfl ⟨m5,m7,trivial⟩⟩
  have win190 (m4 : ¬G.Adj 1 3) (m12 : ¬G.Adj 4 5) : R :=
    ⟨g190, List.mem_of_getElem? (i := 16) rfl, mask hu g190 [(1,3),(4,5)] rfl ⟨m4,m12,trivial⟩⟩
  have win191 (m4 : ¬G.Adj 1 3) (m9 : ¬G.Adj 2 5) : R :=
    ⟨g191, List.mem_of_getElem? (i := 17) rfl, mask hu g191 [(1,3),(2,5)] rfl ⟨m4,m9,trivial⟩⟩
  have win192 (m4 : ¬G.Adj 1 3) (m8 : ¬G.Adj 2 4) : R :=
    ⟨g192, List.mem_of_getElem? (i := 18) rfl, mask hu g192 [(1,3),(2,4)] rfl ⟨m4,m8,trivial⟩⟩
  have win193 (m3 : ¬G.Adj 1 2) (m12 : ¬G.Adj 4 5) : R :=
    ⟨g193, List.mem_of_getElem? (i := 19) rfl, mask hu g193 [(1,2),(4,5)] rfl ⟨m3,m12,trivial⟩⟩
  have win194 (m3 : ¬G.Adj 1 2) (m11 : ¬G.Adj 3 5) : R :=
    ⟨g194, List.mem_of_getElem? (i := 20) rfl, mask hu g194 [(1,2),(3,5)] rfl ⟨m3,m11,trivial⟩⟩
  have win195 (m3 : ¬G.Adj 1 2) (m10 : ¬G.Adj 3 4) : R :=
    ⟨g195, List.mem_of_getElem? (i := 21) rfl, mask hu g195 [(1,2),(3,4)] rfl ⟨m3,m10,trivial⟩⟩
  have fork5
      (c7 : (¬G.Adj 2 3) → R)
      (c8 : (¬G.Adj 2 4) → R)
      (c9 : (¬G.Adj 2 5) → R)
      (c10 : (¬G.Adj 3 4) → R)
      (c11 : (¬G.Adj 3 5) → R)
      (c12 : (¬G.Adj 4 5) → R)
      : R :=
    Classical.byContradiction fun no ↦
      notComplete hf [2, 3, 4, 5] rfl
        ⟨⟨Classical.byContradiction (fun m ↦ no (c7 m)),
         Classical.byContradiction (fun m ↦ no (c8 m)),
         Classical.byContradiction (fun m ↦ no (c9 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c10 m)),
         Classical.byContradiction (fun m ↦ no (c11 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c12 m)),
         trivial⟩,
         trivial,
         trivial⟩
  have split0 (m3 : ¬G.Adj 1 2) (m4 : ¬G.Adj 1 3) : R :=
    fork5
      (fun m7 ↦ win147 m3 m4 m7)
      (fun m8 ↦ win192 m4 m8)
      (fun m9 ↦ win191 m4 m9)
      (fun m10 ↦ win195 m3 m10)
      (fun m11 ↦ win194 m3 m11)
      (fun m12 ↦ win190 m4 m12)
  have split1 (m3 : ¬G.Adj 1 2) (m5 : ¬G.Adj 1 4) : R :=
    fork5
      (fun m7 ↦ win189 m5 m7)
      (fun m8 ↦ win146 m3 m5 m8)
      (fun m9 ↦ win145 m3 m5 m9)
      (fun m10 ↦ win195 m3 m10)
      (fun m11 ↦ win194 m3 m11)
      (fun m12 ↦ win193 m3 m12)
  have split2 (m3 : ¬G.Adj 1 2) (m6 : ¬G.Adj 1 5) : R :=
    fork5
      (fun m7 ↦ win188 m6 m7)
      (fun m8 ↦ win144 m3 m6 m8)
      (fun m9 ↦ win143 m3 m6 m9)
      (fun m10 ↦ win195 m3 m10)
      (fun m11 ↦ win194 m3 m11)
      (fun m12 ↦ win193 m3 m12)
  have fork4
      (c4 : (¬G.Adj 1 3) → R)
      (c5 : (¬G.Adj 1 4) → R)
      (c6 : (¬G.Adj 1 5) → R)
      (c10 : (¬G.Adj 3 4) → R)
      (c11 : (¬G.Adj 3 5) → R)
      (c12 : (¬G.Adj 4 5) → R)
      : R :=
    Classical.byContradiction fun no ↦
      notComplete hf [1, 3, 4, 5] rfl
        ⟨⟨Classical.byContradiction (fun m ↦ no (c4 m)),
         Classical.byContradiction (fun m ↦ no (c5 m)),
         Classical.byContradiction (fun m ↦ no (c6 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c10 m)),
         Classical.byContradiction (fun m ↦ no (c11 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c12 m)),
         trivial⟩,
         trivial,
         trivial⟩
  have split3 (m3 : ¬G.Adj 1 2) : R :=
    fork4
      (fun m4 ↦ split0 m3 m4)
      (fun m5 ↦ split1 m3 m5)
      (fun m6 ↦ split2 m3 m6)
      (fun m10 ↦ win195 m3 m10)
      (fun m11 ↦ win194 m3 m11)
      (fun m12 ↦ win193 m3 m12)
  have split4 (m4 : ¬G.Adj 1 3) (m5 : ¬G.Adj 1 4) : R :=
    fork5
      (fun m7 ↦ win189 m5 m7)
      (fun m8 ↦ win192 m4 m8)
      (fun m9 ↦ win191 m4 m9)
      (fun m10 ↦ win142 m4 m5 m10)
      (fun m11 ↦ win141 m4 m5 m11)
      (fun m12 ↦ win190 m4 m12)
  have split5 (m4 : ¬G.Adj 1 3) (m6 : ¬G.Adj 1 5) : R :=
    fork5
      (fun m7 ↦ win188 m6 m7)
      (fun m8 ↦ win192 m4 m8)
      (fun m9 ↦ win191 m4 m9)
      (fun m10 ↦ win140 m4 m6 m10)
      (fun m11 ↦ win139 m4 m6 m11)
      (fun m12 ↦ win190 m4 m12)
  have fork3
      (c3 : (¬G.Adj 1 2) → R)
      (c5 : (¬G.Adj 1 4) → R)
      (c6 : (¬G.Adj 1 5) → R)
      (c8 : (¬G.Adj 2 4) → R)
      (c9 : (¬G.Adj 2 5) → R)
      (c12 : (¬G.Adj 4 5) → R)
      : R :=
    Classical.byContradiction fun no ↦
      notComplete hf [1, 2, 4, 5] rfl
        ⟨⟨Classical.byContradiction (fun m ↦ no (c3 m)),
         Classical.byContradiction (fun m ↦ no (c5 m)),
         Classical.byContradiction (fun m ↦ no (c6 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c8 m)),
         Classical.byContradiction (fun m ↦ no (c9 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c12 m)),
         trivial⟩,
         trivial,
         trivial⟩
  have split6 (m4 : ¬G.Adj 1 3) : R :=
    fork3
      (fun m3 ↦ split0 m3 m4)
      (fun m5 ↦ split4 m4 m5)
      (fun m6 ↦ split5 m4 m6)
      (fun m8 ↦ win192 m4 m8)
      (fun m9 ↦ win191 m4 m9)
      (fun m12 ↦ win190 m4 m12)
  have split7 (m3 : ¬G.Adj 1 2) (m7 : ¬G.Adj 2 3) : R :=
    fork4
      (fun m4 ↦ win147 m3 m4 m7)
      (fun m5 ↦ win189 m5 m7)
      (fun m6 ↦ win188 m6 m7)
      (fun m10 ↦ win195 m3 m10)
      (fun m11 ↦ win194 m3 m11)
      (fun m12 ↦ win187 m7 m12)
  have split8 (m7 : ¬G.Adj 2 3) (m8 : ¬G.Adj 2 4) : R :=
    fork4
      (fun m4 ↦ win192 m4 m8)
      (fun m5 ↦ win189 m5 m7)
      (fun m6 ↦ win188 m6 m7)
      (fun m10 ↦ win138 m7 m8 m10)
      (fun m11 ↦ win137 m7 m8 m11)
      (fun m12 ↦ win187 m7 m12)
  have split9 (m7 : ¬G.Adj 2 3) (m9 : ¬G.Adj 2 5) : R :=
    fork4
      (fun m4 ↦ win191 m4 m9)
      (fun m5 ↦ win189 m5 m7)
      (fun m6 ↦ win188 m6 m7)
      (fun m10 ↦ win136 m7 m9 m10)
      (fun m11 ↦ win135 m7 m9 m11)
      (fun m12 ↦ win187 m7 m12)
  have split10 (m7 : ¬G.Adj 2 3) : R :=
    fork3
      (fun m3 ↦ split7 m3 m7)
      (fun m5 ↦ win189 m5 m7)
      (fun m6 ↦ win188 m6 m7)
      (fun m8 ↦ split8 m7 m8)
      (fun m9 ↦ split9 m7 m9)
      (fun m12 ↦ win187 m7 m12)
  have fork0
      (c0 : (¬G.Adj 0 1) → R)
      (c1 : (¬G.Adj 0 2) → R)
      (c2 : (¬G.Adj 0 3) → R)
      (c3 : (¬G.Adj 1 2) → R)
      (c4 : (¬G.Adj 1 3) → R)
      (c7 : (¬G.Adj 2 3) → R)
      : R :=
    Classical.byContradiction fun no ↦
      notComplete hf [0, 1, 2, 3] rfl
        ⟨⟨Classical.byContradiction (fun m ↦ no (c0 m)),
         Classical.byContradiction (fun m ↦ no (c1 m)),
         Classical.byContradiction (fun m ↦ no (c2 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c3 m)),
         Classical.byContradiction (fun m ↦ no (c4 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c7 m)),
         trivial⟩,
         trivial,
         trivial⟩
  have split11 : R :=
    fork0
      (fun m0 ↦ bad0 m0)
      (fun m1 ↦ bad1 m1)
      (fun m2 ↦ bad2 m2)
      (fun m3 ↦ split3 m3)
      (fun m4 ↦ split6 m4)
      (fun m7 ↦ split10 m7)
  split11

-- B1321.lean, upper_1321_5. The original constraint splits and contradictions follow.
theorem lift_1321_5 (G : SimpleGraph (Fin 7)) (h : Layered G 0 l1321) (hf : G.CliqueFree 5) :
    ∃ E ∈ entries rows_1321_5, G ≤ graph E :=
  let R := ∃ E ∈ entries rows_1321_5, G ≤ graph E
  have hu := band_1321 G h
  have win232 (m12 : ¬G.Adj 4 5) : R :=
    ⟨g232, List.mem_of_getElem? (i := 0) rfl, mask hu g232 [(4,5)] rfl ⟨m12,trivial⟩⟩
  have win233 (m11 : ¬G.Adj 3 5) : R :=
    ⟨g233, List.mem_of_getElem? (i := 1) rfl, mask hu g233 [(3,5)] rfl ⟨m11,trivial⟩⟩
  have win234 (m10 : ¬G.Adj 3 4) : R :=
    ⟨g234, List.mem_of_getElem? (i := 2) rfl, mask hu g234 [(3,4)] rfl ⟨m10,trivial⟩⟩
  have win235 (m9 : ¬G.Adj 2 5) : R :=
    ⟨g235, List.mem_of_getElem? (i := 3) rfl, mask hu g235 [(2,5)] rfl ⟨m9,trivial⟩⟩
  have win236 (m8 : ¬G.Adj 2 4) : R :=
    ⟨g236, List.mem_of_getElem? (i := 4) rfl, mask hu g236 [(2,4)] rfl ⟨m8,trivial⟩⟩
  have win237 (m7 : ¬G.Adj 2 3) : R :=
    ⟨g237, List.mem_of_getElem? (i := 5) rfl, mask hu g237 [(2,3)] rfl ⟨m7,trivial⟩⟩
  have win238 (m6 : ¬G.Adj 1 5) : R :=
    ⟨g238, List.mem_of_getElem? (i := 6) rfl, mask hu g238 [(1,5)] rfl ⟨m6,trivial⟩⟩
  have win239 (m5 : ¬G.Adj 1 4) : R :=
    ⟨g239, List.mem_of_getElem? (i := 7) rfl, mask hu g239 [(1,4)] rfl ⟨m5,trivial⟩⟩
  have win240 (m4 : ¬G.Adj 1 3) : R :=
    ⟨g240, List.mem_of_getElem? (i := 8) rfl, mask hu g240 [(1,3)] rfl ⟨m4,trivial⟩⟩
  have win241 (m3 : ¬G.Adj 1 2) : R :=
    ⟨g241, List.mem_of_getElem? (i := 9) rfl, mask hu g241 [(1,2)] rfl ⟨m3,trivial⟩⟩
  have fork0
      (c3 : (¬G.Adj 1 2) → R)
      (c4 : (¬G.Adj 1 3) → R)
      (c5 : (¬G.Adj 1 4) → R)
      (c6 : (¬G.Adj 1 5) → R)
      (c7 : (¬G.Adj 2 3) → R)
      (c8 : (¬G.Adj 2 4) → R)
      (c9 : (¬G.Adj 2 5) → R)
      (c10 : (¬G.Adj 3 4) → R)
      (c11 : (¬G.Adj 3 5) → R)
      (c12 : (¬G.Adj 4 5) → R)
      : R :=
    Classical.byContradiction fun no ↦
      notComplete hf [1, 2, 3, 4, 5] rfl
        ⟨⟨Classical.byContradiction (fun m ↦ no (c3 m)),
         Classical.byContradiction (fun m ↦ no (c4 m)),
         Classical.byContradiction (fun m ↦ no (c5 m)),
         Classical.byContradiction (fun m ↦ no (c6 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c7 m)),
         Classical.byContradiction (fun m ↦ no (c8 m)),
         Classical.byContradiction (fun m ↦ no (c9 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c10 m)),
         Classical.byContradiction (fun m ↦ no (c11 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c12 m)),
         trivial⟩,
         trivial,
         trivial⟩
  have split0 : R :=
    fork0
      (fun m3 ↦ win241 m3)
      (fun m4 ↦ win240 m4)
      (fun m5 ↦ win239 m5)
      (fun m6 ↦ win238 m6)
      (fun m7 ↦ win237 m7)
      (fun m8 ↦ win236 m8)
      (fun m9 ↦ win235 m9)
      (fun m10 ↦ win234 m10)
      (fun m11 ↦ win233 m11)
      (fun m12 ↦ win232 m12)
  split0

-- B1321.lean, upper_1321_6. The original constraint splits and contradictions follow.
theorem lift_1321_6 (G : SimpleGraph (Fin 7)) (h : Layered G 0 l1321) :
    ∃ E ∈ entries rows_1321_6, G ≤ graph E :=
  let R := ∃ E ∈ entries rows_1321_6, G ≤ graph E
  have hu := band_1321 G h
  have win253 : R :=
    ⟨g253, List.mem_of_getElem? (i := 0) rfl, mask hu g253 [] rfl trivial⟩
  win253

-- B1222.lean, upper_1222_4. The original constraint splits and contradictions follow.
theorem lift_1222_4 (G : SimpleGraph (Fin 7)) (h : Layered G 0 l1222) (hf : G.CliqueFree 4) :
    ∃ E ∈ entries rows_1222_4, G ≤ graph E :=
  let R := ∃ E ∈ entries rows_1222_4, G ≤ graph E
  have hu := band_1222 G h
  have win96 (m6 : ¬G.Adj 2 4) (m12 : ¬G.Adj 5 6) : R :=
    ⟨g096, List.mem_of_getElem? (i := 0) rfl, mask hu g096 [(2,4),(5,6)] rfl ⟨m6,m12,trivial⟩⟩
  have win97 (m6 : ¬G.Adj 2 4) (m11 : ¬G.Adj 4 6) : R :=
    ⟨g097, List.mem_of_getElem? (i := 1) rfl, mask hu g097 [(2,4),(4,6)] rfl ⟨m6,m11,trivial⟩⟩
  have win98 (m6 : ¬G.Adj 2 4) (m10 : ¬G.Adj 4 5) : R :=
    ⟨g098, List.mem_of_getElem? (i := 2) rfl, mask hu g098 [(2,4),(4,5)] rfl ⟨m6,m10,trivial⟩⟩
  have win99 (m6 : ¬G.Adj 2 4) (m9 : ¬G.Adj 3 6) : R :=
    ⟨g099, List.mem_of_getElem? (i := 3) rfl, mask hu g099 [(2,4),(3,6)] rfl ⟨m6,m9,trivial⟩⟩
  have win100 (m6 : ¬G.Adj 2 4) (m8 : ¬G.Adj 3 5) : R :=
    ⟨g100, List.mem_of_getElem? (i := 4) rfl, mask hu g100 [(2,4),(3,5)] rfl ⟨m6,m8,trivial⟩⟩
  have win101 (m5 : ¬G.Adj 2 3) (m12 : ¬G.Adj 5 6) : R :=
    ⟨g101, List.mem_of_getElem? (i := 5) rfl, mask hu g101 [(2,3),(5,6)] rfl ⟨m5,m12,trivial⟩⟩
  have win102 (m5 : ¬G.Adj 2 3) (m11 : ¬G.Adj 4 6) : R :=
    ⟨g102, List.mem_of_getElem? (i := 6) rfl, mask hu g102 [(2,3),(4,6)] rfl ⟨m5,m11,trivial⟩⟩
  have win103 (m5 : ¬G.Adj 2 3) (m10 : ¬G.Adj 4 5) : R :=
    ⟨g103, List.mem_of_getElem? (i := 7) rfl, mask hu g103 [(2,3),(4,5)] rfl ⟨m5,m10,trivial⟩⟩
  have win104 (m5 : ¬G.Adj 2 3) (m9 : ¬G.Adj 3 6) : R :=
    ⟨g104, List.mem_of_getElem? (i := 8) rfl, mask hu g104 [(2,3),(3,6)] rfl ⟨m5,m9,trivial⟩⟩
  have win105 (m5 : ¬G.Adj 2 3) (m8 : ¬G.Adj 3 5) : R :=
    ⟨g105, List.mem_of_getElem? (i := 9) rfl, mask hu g105 [(2,3),(3,5)] rfl ⟨m5,m8,trivial⟩⟩
  have win106 (m4 : ¬G.Adj 1 4) (m12 : ¬G.Adj 5 6) : R :=
    ⟨g106, List.mem_of_getElem? (i := 10) rfl, mask hu g106 [(1,4),(5,6)] rfl ⟨m4,m12,trivial⟩⟩
  have win107 (m4 : ¬G.Adj 1 4) (m11 : ¬G.Adj 4 6) : R :=
    ⟨g107, List.mem_of_getElem? (i := 11) rfl, mask hu g107 [(1,4),(4,6)] rfl ⟨m4,m11,trivial⟩⟩
  have win108 (m4 : ¬G.Adj 1 4) (m10 : ¬G.Adj 4 5) : R :=
    ⟨g108, List.mem_of_getElem? (i := 12) rfl, mask hu g108 [(1,4),(4,5)] rfl ⟨m4,m10,trivial⟩⟩
  have win109 (m4 : ¬G.Adj 1 4) (m9 : ¬G.Adj 3 6) : R :=
    ⟨g109, List.mem_of_getElem? (i := 13) rfl, mask hu g109 [(1,4),(3,6)] rfl ⟨m4,m9,trivial⟩⟩
  have win110 (m4 : ¬G.Adj 1 4) (m8 : ¬G.Adj 3 5) : R :=
    ⟨g110, List.mem_of_getElem? (i := 14) rfl, mask hu g110 [(1,4),(3,5)] rfl ⟨m4,m8,trivial⟩⟩
  have win111 (m3 : ¬G.Adj 1 3) (m12 : ¬G.Adj 5 6) : R :=
    ⟨g111, List.mem_of_getElem? (i := 15) rfl, mask hu g111 [(1,3),(5,6)] rfl ⟨m3,m12,trivial⟩⟩
  have win112 (m3 : ¬G.Adj 1 3) (m11 : ¬G.Adj 4 6) : R :=
    ⟨g112, List.mem_of_getElem? (i := 16) rfl, mask hu g112 [(1,3),(4,6)] rfl ⟨m3,m11,trivial⟩⟩
  have win113 (m3 : ¬G.Adj 1 3) (m10 : ¬G.Adj 4 5) : R :=
    ⟨g113, List.mem_of_getElem? (i := 17) rfl, mask hu g113 [(1,3),(4,5)] rfl ⟨m3,m10,trivial⟩⟩
  have win114 (m3 : ¬G.Adj 1 3) (m9 : ¬G.Adj 3 6) : R :=
    ⟨g114, List.mem_of_getElem? (i := 18) rfl, mask hu g114 [(1,3),(3,6)] rfl ⟨m3,m9,trivial⟩⟩
  have win115 (m3 : ¬G.Adj 1 3) (m8 : ¬G.Adj 3 5) : R :=
    ⟨g115, List.mem_of_getElem? (i := 19) rfl, mask hu g115 [(1,3),(3,5)] rfl ⟨m3,m8,trivial⟩⟩
  have win116 (m2 : ¬G.Adj 1 2) (m12 : ¬G.Adj 5 6) : R :=
    ⟨g116, List.mem_of_getElem? (i := 20) rfl, mask hu g116 [(1,2),(5,6)] rfl ⟨m2,m12,trivial⟩⟩
  have win117 (m2 : ¬G.Adj 1 2) (m11 : ¬G.Adj 4 6) : R :=
    ⟨g117, List.mem_of_getElem? (i := 21) rfl, mask hu g117 [(1,2),(4,6)] rfl ⟨m2,m11,trivial⟩⟩
  have win118 (m2 : ¬G.Adj 1 2) (m10 : ¬G.Adj 4 5) : R :=
    ⟨g118, List.mem_of_getElem? (i := 22) rfl, mask hu g118 [(1,2),(4,5)] rfl ⟨m2,m10,trivial⟩⟩
  have win119 (m2 : ¬G.Adj 1 2) (m9 : ¬G.Adj 3 6) : R :=
    ⟨g119, List.mem_of_getElem? (i := 23) rfl, mask hu g119 [(1,2),(3,6)] rfl ⟨m2,m9,trivial⟩⟩
  have win120 (m2 : ¬G.Adj 1 2) (m8 : ¬G.Adj 3 5) : R :=
    ⟨g120, List.mem_of_getElem? (i := 24) rfl, mask hu g120 [(1,2),(3,5)] rfl ⟨m2,m8,trivial⟩⟩
  have win152 (m7 : ¬G.Adj 3 4) : R :=
    ⟨g152, List.mem_of_getElem? (i := 25) rfl, mask hu g152 [(3,4)] rfl ⟨m7,trivial⟩⟩
  have fork1
      (c7 : (¬G.Adj 3 4) → R)
      (c8 : (¬G.Adj 3 5) → R)
      (c9 : (¬G.Adj 3 6) → R)
      (c10 : (¬G.Adj 4 5) → R)
      (c11 : (¬G.Adj 4 6) → R)
      (c12 : (¬G.Adj 5 6) → R)
      : R :=
    Classical.byContradiction fun no ↦
      notComplete hf [3, 4, 5, 6] rfl
        ⟨⟨Classical.byContradiction (fun m ↦ no (c7 m)),
         Classical.byContradiction (fun m ↦ no (c8 m)),
         Classical.byContradiction (fun m ↦ no (c9 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c10 m)),
         Classical.byContradiction (fun m ↦ no (c11 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c12 m)),
         trivial⟩,
         trivial,
         trivial⟩
  have split0 (m2 : ¬G.Adj 1 2) : R :=
    fork1
      (fun m7 ↦ win152 m7)
      (fun m8 ↦ win120 m2 m8)
      (fun m9 ↦ win119 m2 m9)
      (fun m10 ↦ win118 m2 m10)
      (fun m11 ↦ win117 m2 m11)
      (fun m12 ↦ win116 m2 m12)
  have split1 (m3 : ¬G.Adj 1 3) : R :=
    fork1
      (fun m7 ↦ win152 m7)
      (fun m8 ↦ win115 m3 m8)
      (fun m9 ↦ win114 m3 m9)
      (fun m10 ↦ win113 m3 m10)
      (fun m11 ↦ win112 m3 m11)
      (fun m12 ↦ win111 m3 m12)
  have split2 (m4 : ¬G.Adj 1 4) : R :=
    fork1
      (fun m7 ↦ win152 m7)
      (fun m8 ↦ win110 m4 m8)
      (fun m9 ↦ win109 m4 m9)
      (fun m10 ↦ win108 m4 m10)
      (fun m11 ↦ win107 m4 m11)
      (fun m12 ↦ win106 m4 m12)
  have split3 (m5 : ¬G.Adj 2 3) : R :=
    fork1
      (fun m7 ↦ win152 m7)
      (fun m8 ↦ win105 m5 m8)
      (fun m9 ↦ win104 m5 m9)
      (fun m10 ↦ win103 m5 m10)
      (fun m11 ↦ win102 m5 m11)
      (fun m12 ↦ win101 m5 m12)
  have split4 (m6 : ¬G.Adj 2 4) : R :=
    fork1
      (fun m7 ↦ win152 m7)
      (fun m8 ↦ win100 m6 m8)
      (fun m9 ↦ win99 m6 m9)
      (fun m10 ↦ win98 m6 m10)
      (fun m11 ↦ win97 m6 m11)
      (fun m12 ↦ win96 m6 m12)
  have fork0
      (c2 : (¬G.Adj 1 2) → R)
      (c3 : (¬G.Adj 1 3) → R)
      (c4 : (¬G.Adj 1 4) → R)
      (c5 : (¬G.Adj 2 3) → R)
      (c6 : (¬G.Adj 2 4) → R)
      (c7 : (¬G.Adj 3 4) → R)
      : R :=
    Classical.byContradiction fun no ↦
      notComplete hf [1, 2, 3, 4] rfl
        ⟨⟨Classical.byContradiction (fun m ↦ no (c2 m)),
         Classical.byContradiction (fun m ↦ no (c3 m)),
         Classical.byContradiction (fun m ↦ no (c4 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c5 m)),
         Classical.byContradiction (fun m ↦ no (c6 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c7 m)),
         trivial⟩,
         trivial,
         trivial⟩
  have split5 : R :=
    fork0
      (fun m2 ↦ split0 m2)
      (fun m3 ↦ split1 m3)
      (fun m4 ↦ split2 m4)
      (fun m5 ↦ split3 m5)
      (fun m6 ↦ split4 m6)
      (fun m7 ↦ win152 m7)
  split5

-- B1222.lean, upper_1222_5. The original constraint splits and contradictions follow.
theorem lift_1222_5 (G : SimpleGraph (Fin 7)) (h : Layered G 0 l1222) :
    ∃ E ∈ entries rows_1222_5, G ≤ graph E :=
  let R := ∃ E ∈ entries rows_1222_5, G ≤ graph E
  have hu := band_1222 G h
  have win200 : R :=
    ⟨g200, List.mem_of_getElem? (i := 0) rfl, mask hu g200 [] rfl trivial⟩
  win200

-- B12221.lean, upper_12221_4. The original constraint splits and contradictions follow.
theorem lift_12221_4 (G : SimpleGraph (Fin 8)) (h : Layered G 0 l12221) (hf : G.CliqueFree 4) :
    ∃ E ∈ entries rows_12221_4, G ≤ graph E :=
  let R := ∃ E ∈ entries rows_12221_4, G ≤ graph E
  have hu := band_12221 G h
  have win206 (m6 : ¬G.Adj 2 4) (m12 : ¬G.Adj 5 6) : R :=
    ⟨g206, List.mem_of_getElem? (i := 0) rfl, mask hu g206 [(2,4),(5,6)] rfl ⟨m6,m12,trivial⟩⟩
  have win207 (m6 : ¬G.Adj 2 4) (m11 : ¬G.Adj 4 6) : R :=
    ⟨g207, List.mem_of_getElem? (i := 1) rfl, mask hu g207 [(2,4),(4,6)] rfl ⟨m6,m11,trivial⟩⟩
  have win208 (m6 : ¬G.Adj 2 4) (m10 : ¬G.Adj 4 5) : R :=
    ⟨g208, List.mem_of_getElem? (i := 2) rfl, mask hu g208 [(2,4),(4,5)] rfl ⟨m6,m10,trivial⟩⟩
  have win209 (m6 : ¬G.Adj 2 4) (m9 : ¬G.Adj 3 6) : R :=
    ⟨g209, List.mem_of_getElem? (i := 3) rfl, mask hu g209 [(2,4),(3,6)] rfl ⟨m6,m9,trivial⟩⟩
  have win210 (m6 : ¬G.Adj 2 4) (m8 : ¬G.Adj 3 5) : R :=
    ⟨g210, List.mem_of_getElem? (i := 4) rfl, mask hu g210 [(2,4),(3,5)] rfl ⟨m6,m8,trivial⟩⟩
  have win211 (m5 : ¬G.Adj 2 3) (m12 : ¬G.Adj 5 6) : R :=
    ⟨g211, List.mem_of_getElem? (i := 5) rfl, mask hu g211 [(2,3),(5,6)] rfl ⟨m5,m12,trivial⟩⟩
  have win212 (m5 : ¬G.Adj 2 3) (m11 : ¬G.Adj 4 6) : R :=
    ⟨g212, List.mem_of_getElem? (i := 6) rfl, mask hu g212 [(2,3),(4,6)] rfl ⟨m5,m11,trivial⟩⟩
  have win213 (m5 : ¬G.Adj 2 3) (m10 : ¬G.Adj 4 5) : R :=
    ⟨g213, List.mem_of_getElem? (i := 7) rfl, mask hu g213 [(2,3),(4,5)] rfl ⟨m5,m10,trivial⟩⟩
  have win214 (m5 : ¬G.Adj 2 3) (m9 : ¬G.Adj 3 6) : R :=
    ⟨g214, List.mem_of_getElem? (i := 8) rfl, mask hu g214 [(2,3),(3,6)] rfl ⟨m5,m9,trivial⟩⟩
  have win215 (m5 : ¬G.Adj 2 3) (m8 : ¬G.Adj 3 5) : R :=
    ⟨g215, List.mem_of_getElem? (i := 9) rfl, mask hu g215 [(2,3),(3,5)] rfl ⟨m5,m8,trivial⟩⟩
  have win216 (m4 : ¬G.Adj 1 4) (m12 : ¬G.Adj 5 6) : R :=
    ⟨g216, List.mem_of_getElem? (i := 10) rfl, mask hu g216 [(1,4),(5,6)] rfl ⟨m4,m12,trivial⟩⟩
  have win217 (m4 : ¬G.Adj 1 4) (m11 : ¬G.Adj 4 6) : R :=
    ⟨g217, List.mem_of_getElem? (i := 11) rfl, mask hu g217 [(1,4),(4,6)] rfl ⟨m4,m11,trivial⟩⟩
  have win218 (m4 : ¬G.Adj 1 4) (m10 : ¬G.Adj 4 5) : R :=
    ⟨g218, List.mem_of_getElem? (i := 12) rfl, mask hu g218 [(1,4),(4,5)] rfl ⟨m4,m10,trivial⟩⟩
  have win219 (m4 : ¬G.Adj 1 4) (m9 : ¬G.Adj 3 6) : R :=
    ⟨g219, List.mem_of_getElem? (i := 13) rfl, mask hu g219 [(1,4),(3,6)] rfl ⟨m4,m9,trivial⟩⟩
  have win220 (m4 : ¬G.Adj 1 4) (m8 : ¬G.Adj 3 5) : R :=
    ⟨g220, List.mem_of_getElem? (i := 14) rfl, mask hu g220 [(1,4),(3,5)] rfl ⟨m4,m8,trivial⟩⟩
  have win221 (m3 : ¬G.Adj 1 3) (m12 : ¬G.Adj 5 6) : R :=
    ⟨g221, List.mem_of_getElem? (i := 15) rfl, mask hu g221 [(1,3),(5,6)] rfl ⟨m3,m12,trivial⟩⟩
  have win222 (m3 : ¬G.Adj 1 3) (m11 : ¬G.Adj 4 6) : R :=
    ⟨g222, List.mem_of_getElem? (i := 16) rfl, mask hu g222 [(1,3),(4,6)] rfl ⟨m3,m11,trivial⟩⟩
  have win223 (m3 : ¬G.Adj 1 3) (m10 : ¬G.Adj 4 5) : R :=
    ⟨g223, List.mem_of_getElem? (i := 17) rfl, mask hu g223 [(1,3),(4,5)] rfl ⟨m3,m10,trivial⟩⟩
  have win224 (m3 : ¬G.Adj 1 3) (m9 : ¬G.Adj 3 6) : R :=
    ⟨g224, List.mem_of_getElem? (i := 18) rfl, mask hu g224 [(1,3),(3,6)] rfl ⟨m3,m9,trivial⟩⟩
  have win225 (m3 : ¬G.Adj 1 3) (m8 : ¬G.Adj 3 5) : R :=
    ⟨g225, List.mem_of_getElem? (i := 19) rfl, mask hu g225 [(1,3),(3,5)] rfl ⟨m3,m8,trivial⟩⟩
  have win226 (m2 : ¬G.Adj 1 2) (m12 : ¬G.Adj 5 6) : R :=
    ⟨g226, List.mem_of_getElem? (i := 20) rfl, mask hu g226 [(1,2),(5,6)] rfl ⟨m2,m12,trivial⟩⟩
  have win227 (m2 : ¬G.Adj 1 2) (m11 : ¬G.Adj 4 6) : R :=
    ⟨g227, List.mem_of_getElem? (i := 21) rfl, mask hu g227 [(1,2),(4,6)] rfl ⟨m2,m11,trivial⟩⟩
  have win228 (m2 : ¬G.Adj 1 2) (m10 : ¬G.Adj 4 5) : R :=
    ⟨g228, List.mem_of_getElem? (i := 22) rfl, mask hu g228 [(1,2),(4,5)] rfl ⟨m2,m10,trivial⟩⟩
  have win229 (m2 : ¬G.Adj 1 2) (m9 : ¬G.Adj 3 6) : R :=
    ⟨g229, List.mem_of_getElem? (i := 23) rfl, mask hu g229 [(1,2),(3,6)] rfl ⟨m2,m9,trivial⟩⟩
  have win230 (m2 : ¬G.Adj 1 2) (m8 : ¬G.Adj 3 5) : R :=
    ⟨g230, List.mem_of_getElem? (i := 24) rfl, mask hu g230 [(1,2),(3,5)] rfl ⟨m2,m8,trivial⟩⟩
  have win252 (m7 : ¬G.Adj 3 4) : R :=
    ⟨g252, List.mem_of_getElem? (i := 25) rfl, mask hu g252 [(3,4)] rfl ⟨m7,trivial⟩⟩
  have fork1
      (c7 : (¬G.Adj 3 4) → R)
      (c8 : (¬G.Adj 3 5) → R)
      (c9 : (¬G.Adj 3 6) → R)
      (c10 : (¬G.Adj 4 5) → R)
      (c11 : (¬G.Adj 4 6) → R)
      (c12 : (¬G.Adj 5 6) → R)
      : R :=
    Classical.byContradiction fun no ↦
      notComplete hf [3, 4, 5, 6] rfl
        ⟨⟨Classical.byContradiction (fun m ↦ no (c7 m)),
         Classical.byContradiction (fun m ↦ no (c8 m)),
         Classical.byContradiction (fun m ↦ no (c9 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c10 m)),
         Classical.byContradiction (fun m ↦ no (c11 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c12 m)),
         trivial⟩,
         trivial,
         trivial⟩
  have split0 (m2 : ¬G.Adj 1 2) : R :=
    fork1
      (fun m7 ↦ win252 m7)
      (fun m8 ↦ win230 m2 m8)
      (fun m9 ↦ win229 m2 m9)
      (fun m10 ↦ win228 m2 m10)
      (fun m11 ↦ win227 m2 m11)
      (fun m12 ↦ win226 m2 m12)
  have split1 (m3 : ¬G.Adj 1 3) : R :=
    fork1
      (fun m7 ↦ win252 m7)
      (fun m8 ↦ win225 m3 m8)
      (fun m9 ↦ win224 m3 m9)
      (fun m10 ↦ win223 m3 m10)
      (fun m11 ↦ win222 m3 m11)
      (fun m12 ↦ win221 m3 m12)
  have split2 (m4 : ¬G.Adj 1 4) : R :=
    fork1
      (fun m7 ↦ win252 m7)
      (fun m8 ↦ win220 m4 m8)
      (fun m9 ↦ win219 m4 m9)
      (fun m10 ↦ win218 m4 m10)
      (fun m11 ↦ win217 m4 m11)
      (fun m12 ↦ win216 m4 m12)
  have split3 (m5 : ¬G.Adj 2 3) : R :=
    fork1
      (fun m7 ↦ win252 m7)
      (fun m8 ↦ win215 m5 m8)
      (fun m9 ↦ win214 m5 m9)
      (fun m10 ↦ win213 m5 m10)
      (fun m11 ↦ win212 m5 m11)
      (fun m12 ↦ win211 m5 m12)
  have split4 (m6 : ¬G.Adj 2 4) : R :=
    fork1
      (fun m7 ↦ win252 m7)
      (fun m8 ↦ win210 m6 m8)
      (fun m9 ↦ win209 m6 m9)
      (fun m10 ↦ win208 m6 m10)
      (fun m11 ↦ win207 m6 m11)
      (fun m12 ↦ win206 m6 m12)
  have fork0
      (c2 : (¬G.Adj 1 2) → R)
      (c3 : (¬G.Adj 1 3) → R)
      (c4 : (¬G.Adj 1 4) → R)
      (c5 : (¬G.Adj 2 3) → R)
      (c6 : (¬G.Adj 2 4) → R)
      (c7 : (¬G.Adj 3 4) → R)
      : R :=
    Classical.byContradiction fun no ↦
      notComplete hf [1, 2, 3, 4] rfl
        ⟨⟨Classical.byContradiction (fun m ↦ no (c2 m)),
         Classical.byContradiction (fun m ↦ no (c3 m)),
         Classical.byContradiction (fun m ↦ no (c4 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c5 m)),
         Classical.byContradiction (fun m ↦ no (c6 m)),
         trivial⟩,
         ⟨Classical.byContradiction (fun m ↦ no (c7 m)),
         trivial⟩,
         trivial,
         trivial⟩
  have split5 : R :=
    fork0
      (fun m2 ↦ split0 m2)
      (fun m3 ↦ split1 m3)
      (fun m4 ↦ split2 m4)
      (fun m5 ↦ split3 m5)
      (fun m6 ↦ split4 m6)
      (fun m7 ↦ win252 m7)
  split5

-- B12221.lean, upper_12221_5. The original constraint splits and contradictions follow.
theorem lift_12221_5 (G : SimpleGraph (Fin 8)) (h : Layered G 0 l12221) :
    ∃ E ∈ entries rows_12221_5, G ≤ graph E :=
  let R := ∃ E ∈ entries rows_12221_5, G ≤ graph E
  have hu := band_12221 G h
  have win255 : R :=
    ⟨g255, List.mem_of_getElem? (i := 0) rfl, mask hu g255 [] rfl trivial⟩
  win255

end G32Cover
