import Patterns
namespace Bridge
open Count25 Count25.Classify Count25.Local Orb
variable {h n : ℕ} {P : Net} {E : EdgeList n} {T : Tile h}

def Piece (P : Net) (T : Tile h) :=
  ∀ {d s : ℕ} {B : Band d}, Looks B s T → Nonempty (Part B P s (s+h))

theorem byMap (m : Maps E T) (e : Based E P) : Piece P T :=
  fun l => m e l

theorem oneA (a : one P) : Piece P tA := by
  obtain ⟨E,m,e⟩ := a
  obtain rfl := List.mem_singleton.mp (show E ∈ [g004] from m)
  exact byMap map004 e

theorem twoAA (a : twoFull P) : Piece P (tAA false false) := by
  obtain ⟨E,m,e⟩ := a
  obtain rfl := List.mem_singleton.mp (show E ∈ [g061] from m)
  exact byMap map061 e

theorem shortAA (a : twoK4 P) : ∃ b : Bool, Piece P (tAA b (!b)) := by
  obtain ⟨E,m,e⟩ := a
  change E ∈ [g034,g042] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · exact ⟨false,byMap map034 e⟩
  · exact ⟨true,byMap map042 e⟩

theorem longA4 (a : longK4 P) : Piece P (tAAA true) := by
  obtain ⟨E,m,e⟩ := a
  obtain rfl := List.mem_singleton.mp (show E ∈ [g252] from m)
  exact byMap map252 e

theorem longA5 (a : longK5 P) : Piece P (tAAA false) := by
  obtain ⟨E,m,e⟩ := a
  obtain rfl := List.mem_singleton.mp (show E ∈ [g255] from m)
  exact byMap map255 e

theorem mix4 (a : shortK4 P) : ∃ rev, Piece P (tMix rev true true) := by
  rcases a with ⟨E,m,e⟩|⟨E,m,e⟩
  · simp only [win_1231_4,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    · exact ⟨false,byMap map203 e⟩
    · exact ⟨false,byMap map204 e⟩
    · exact ⟨false,byMap map205 e⟩
  · simp only [win_1321_4,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    · exact ⟨true,byMap map187 e⟩
    · exact ⟨true,byMap map190 e⟩
    · exact ⟨true,byMap map193 e⟩

theorem mix5 (a : shortK5 P) : ∃ rev, ∃ b : Bool, Piece P (tMix rev b (!b)) := by
  rcases a with ⟨E,m,e⟩|⟨E,m,e⟩
  · simp only [win_1231_5,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl
    · exact ⟨false,false,byMap map242 e⟩
    · exact ⟨false,false,byMap map243 e⟩
    · exact ⟨false,false,byMap map244 e⟩
    · exact ⟨false,true,byMap map251 e⟩
  · simp only [win_1321_5,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl
    · exact ⟨true,true,byMap map232 e⟩
    · exact ⟨true,false,byMap map237 e⟩
    · exact ⟨true,false,byMap map240 e⟩
    · exact ⟨true,false,byMap map241 e⟩

theorem mix6 (a : threeFull P) : ∃ rev, Piece P (tMix rev false false) := by
  rcases a with ⟨E,m,e⟩|⟨E,m,e⟩
  · obtain rfl := List.mem_singleton.mp (show E ∈ [g254] from m)
    exact ⟨false,byMap map254 e⟩
  · obtain rfl := List.mem_singleton.mp (show E ∈ [g253] from m)
    exact ⟨true,byMap map253 e⟩

theorem both5 (b : Bool) : ∃ P, shortK5 P ∧ Piece P (tMix false b (!b)) := by
  cases b
  · obtain ⟨P,e,_⟩ := cert_1231_5_g242
    exact ⟨P,.inl ⟨g242,by decide,e⟩,byMap map242 e⟩
  · obtain ⟨P,e,_⟩ := cert_1231_5_g251
    exact ⟨P,.inl ⟨g251,by decide,e⟩,byMap map251 e⟩
end Bridge
