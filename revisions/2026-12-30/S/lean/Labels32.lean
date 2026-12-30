import Cases
open Count25 Count25.Local Count25.TreeDP
namespace Trees32
set_option maxHeartbeats 6000000
set_option maxRecDepth 6000
def rows_12_4 : List (Row 2) :=
  [([],g000,3)]
theorem check_12_4 : cell l12 rows_12_4 3 1 1 win_12_4 :=
  ⟨⟨⟨of_decide_eq_true rfl,rfl,g000_count⟩,trivial⟩,of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,
    of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,of_decide_eq_true rfl⟩
def rows_12_5 : List (Row 2) :=
  [([],g000,3)]
theorem check_12_5 : cell l12 rows_12_5 3 1 1 win_12_4 :=
  ⟨⟨⟨of_decide_eq_true rfl,rfl,g000_count⟩,trivial⟩,of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,
    of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,of_decide_eq_true rfl⟩
def rows_131_4 : List (Row 4) :=
  [([(2,3)],g019,45),
    ([(1,3)],g020,45),
    ([(1,2)],g021,45)]
theorem check_131_4 : cell l131 rows_131_4 45 3 3 win_131_4 :=
  ⟨⟨⟨of_decide_eq_true rfl,rfl,g019_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g020_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g021_count⟩,trivial⟩,of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,
    of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,of_decide_eq_true rfl⟩
def rows_131_5 : List (Row 4) :=
  [([],g029,75)]
theorem check_131_5 : cell l131 rows_131_5 75 1 1 win_131_5 :=
  ⟨⟨⟨of_decide_eq_true rfl,rfl,g029_count⟩,trivial⟩,of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,
    of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,of_decide_eq_true rfl⟩
def rows_121_4 : List (Row 3) :=
  [([],g004,8)]
theorem check_121_4 : cell l121 rows_121_4 8 1 1 win_121_4 :=
  ⟨⟨⟨of_decide_eq_true rfl,rfl,g004_count⟩,trivial⟩,of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,
    of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,of_decide_eq_true rfl⟩
def rows_121_5 : List (Row 3) :=
  [([],g004,8)]
theorem check_121_5 : cell l121 rows_121_5 8 1 1 win_121_4 :=
  ⟨⟨⟨of_decide_eq_true rfl,rfl,g004_count⟩,trivial⟩,of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,
    of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,of_decide_eq_true rfl⟩
def rows_122_4 : List (Row 4) :=
  [([(3,4)],g010,20),
    ([(2,4)],g011,21),
    ([(2,3)],g012,21),
    ([(1,4)],g013,21),
    ([(1,3)],g014,21),
    ([(1,2)],g015,24)]
theorem check_122_4 : cell l122 rows_122_4 24 6 1 win_122_4 :=
  ⟨⟨⟨of_decide_eq_true rfl,rfl,g010_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g011_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g012_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g013_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g014_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g015_count⟩,trivial⟩,of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,
    of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,of_decide_eq_true rfl⟩
def rows_122_5 : List (Row 4) :=
  [([],g022,40)]
theorem check_122_5 : cell l122 rows_122_5 40 1 1 win_122_5 :=
  ⟨⟨⟨of_decide_eq_true rfl,rfl,g022_count⟩,trivial⟩,of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,
    of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,of_decide_eq_true rfl⟩
def rows_13_4 : List (Row 3) :=
  [([(2,3)],g001,8),
    ([(1,3)],g002,8),
    ([(1,2)],g003,8)]
theorem check_13_4 : cell l13 rows_13_4 8 3 3 win_13_4 :=
  ⟨⟨⟨of_decide_eq_true rfl,rfl,g001_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g002_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g003_count⟩,trivial⟩,of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,
    of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,of_decide_eq_true rfl⟩
def rows_13_5 : List (Row 3) :=
  [([],g005,16)]
theorem check_13_5 : cell l13 rows_13_5 16 1 1 win_13_5 :=
  ⟨⟨⟨of_decide_eq_true rfl,rfl,g005_count⟩,trivial⟩,of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,
    of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,of_decide_eq_true rfl⟩
def rows_1221_4 : List (Row 5) :=
  [([(3,4)],g034,60),
    ([(2,4)],g035,55),
    ([(2,3)],g036,55),
    ([(1,4)],g038,55),
    ([(1,3)],g040,55),
    ([(1,2)],g042,60)]
theorem check_1221_4 : cell l1221 rows_1221_4 60 6 2 win_1221_4 :=
  ⟨⟨⟨of_decide_eq_true rfl,rfl,g034_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g035_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g036_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g038_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g040_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g042_count⟩,trivial⟩,of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,
    of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,of_decide_eq_true rfl⟩
def rows_1221_5 : List (Row 5) :=
  [([],g061,100)]
theorem check_1221_5 : cell l1221 rows_1221_5 100 1 1 win_1221_5 :=
  ⟨⟨⟨of_decide_eq_true rfl,rfl,g061_count⟩,trivial⟩,of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,
    of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,of_decide_eq_true rfl⟩
def rows_14_4 : List (Row 4) :=
  [([(2,3),(2,4),(3,4)],g006,20),
    ([(1,3),(1,4),(3,4)],g007,20),
    ([(1,2),(1,4),(2,4)],g008,20),
    ([(1,2),(1,3),(2,3)],g009,20),
    ([(1,4),(2,3)],g016,45),
    ([(1,3),(2,4)],g017,45),
    ([(1,2),(3,4)],g018,45)]
theorem check_14_4 : cell l14 rows_14_4 45 7 3 win_14_4 :=
  ⟨⟨⟨of_decide_eq_true rfl,rfl,g006_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g007_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g008_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g009_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g016_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g017_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g018_count⟩,trivial⟩,of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,
    of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,of_decide_eq_true rfl⟩
def rows_14_5 : List (Row 4) :=
  [([(3,4)],g023,75),
    ([(2,4)],g024,75),
    ([(2,3)],g025,75),
    ([(1,4)],g026,75),
    ([(1,3)],g027,75),
    ([(1,2)],g028,75)]
theorem check_14_5 : cell l14 rows_14_5 75 6 6 win_14_5 :=
  ⟨⟨⟨of_decide_eq_true rfl,rfl,g023_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g024_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g025_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g026_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g027_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g028_count⟩,trivial⟩,of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,
    of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,of_decide_eq_true rfl⟩
def rows_14_6 : List (Row 4) :=
  [([],g043,125)]
theorem check_14_6 : cell l14 rows_14_6 125 1 1 win_14_6 :=
  ⟨⟨⟨of_decide_eq_true rfl,rfl,g043_count⟩,trivial⟩,of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,
    of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,of_decide_eq_true rfl⟩
def rows_141_4 : List (Row 5) :=
  [([(2,3),(2,4),(3,4)],g073,216),
    ([(1,3),(1,4),(3,4)],g074,216),
    ([(1,2),(1,4),(2,4)],g075,216),
    ([(1,2),(1,3),(2,3)],g076,216),
    ([(1,4),(2,3)],g121,384),
    ([(1,3),(2,4)],g122,384),
    ([(1,2),(3,4)],g123,384)]
theorem check_141_4 : cell l141 rows_141_4 384 7 3 win_141_4 :=
  ⟨⟨⟨of_decide_eq_true rfl,rfl,g073_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g074_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g075_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g076_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g121_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g122_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g123_count⟩,trivial⟩,of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,
    of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,of_decide_eq_true rfl⟩
def rows_141_5 : List (Row 5) :=
  [([(3,4)],g180,576),
    ([(2,4)],g181,576),
    ([(2,3)],g182,576),
    ([(1,4)],g183,576),
    ([(1,3)],g184,576),
    ([(1,2)],g185,576)]
theorem check_141_5 : cell l141 rows_141_5 576 6 6 win_141_5 :=
  ⟨⟨⟨of_decide_eq_true rfl,rfl,g180_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g181_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g182_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g183_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g184_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g185_count⟩,trivial⟩,of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,
    of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,of_decide_eq_true rfl⟩
def rows_141_6 : List (Row 5) :=
  [([],g231,864)]
theorem check_141_6 : cell l141 rows_141_6 864 1 1 win_141_6 :=
  ⟨⟨⟨of_decide_eq_true rfl,rfl,g231_count⟩,trivial⟩,of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,
    of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,of_decide_eq_true rfl⟩
def rows_123_4 : List (Row 5) :=
  [([(3,4),(3,5),(4,5)],g030,48),
    ([(2,4),(2,5),(4,5)],g031,52),
    ([(2,3),(2,5),(3,5)],g032,52),
    ([(2,3),(2,4),(3,4)],g033,52),
    ([(1,4),(1,5),(4,5)],g037,52),
    ([(1,3),(1,5),(3,5)],g039,52),
    ([(1,3),(1,4),(3,4)],g041,52),
    ([(2,5),(3,4)],g057,111),
    ([(2,4),(3,5)],g058,111),
    ([(2,3),(4,5)],g059,111),
    ([(1,5),(3,4)],g060,111),
    ([(1,5),(2,4)],g062,114),
    ([(1,5),(2,3)],g063,114),
    ([(1,4),(3,5)],g064,111),
    ([(1,4),(2,5)],g065,114),
    ([(1,4),(2,3)],g066,114),
    ([(1,3),(4,5)],g067,111),
    ([(1,3),(2,5)],g068,114),
    ([(1,3),(2,4)],g069,114),
    ([(1,2),(4,5)],g070,120),
    ([(1,2),(3,5)],g071,120),
    ([(1,2),(3,4)],g072,120)]
theorem check_123_4 : cell l123 rows_123_4 120 22 3 win_123_4 :=
  ⟨⟨⟨of_decide_eq_true rfl,rfl,g030_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g031_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g032_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g033_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g037_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g039_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g041_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g057_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g058_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g059_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g060_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g062_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g063_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g064_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g065_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g066_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g067_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g068_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g069_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g070_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g071_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g072_count⟩,trivial⟩,of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,
    of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,of_decide_eq_true rfl⟩
def rows_123_5 : List (Row 5) :=
  [([(4,5)],g086,180),
    ([(3,5)],g087,180),
    ([(3,4)],g088,180),
    ([(2,5)],g089,185),
    ([(2,4)],g090,185),
    ([(2,3)],g091,185),
    ([(1,5)],g092,185),
    ([(1,4)],g093,185),
    ([(1,3)],g094,185),
    ([(1,2)],g095,200)]
theorem check_123_5 : cell l123 rows_123_5 200 10 1 win_123_5 :=
  ⟨⟨⟨of_decide_eq_true rfl,rfl,g086_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g087_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g088_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g089_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g090_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g091_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g092_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g093_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g094_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g095_count⟩,trivial⟩,of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,
    of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,of_decide_eq_true rfl⟩
def rows_123_6 : List (Row 5) :=
  [([],g134,300)]
theorem check_123_6 : cell l123 rows_123_6 300 1 1 win_123_6 :=
  ⟨⟨⟨of_decide_eq_true rfl,rfl,g134_count⟩,trivial⟩,of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,
    of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,of_decide_eq_true rfl⟩
def rows_132_4 : List (Row 5) :=
  [([(2,3),(2,5),(3,5)],g044,111),
    ([(2,3),(2,5),(3,4)],g045,121),
    ([(2,3),(2,4),(3,5)],g046,121),
    ([(2,3),(2,4),(3,4)],g047,111),
    ([(1,3),(1,5),(3,5)],g048,111),
    ([(1,3),(1,5),(3,4)],g049,121),
    ([(1,3),(1,4),(3,5)],g050,121),
    ([(1,3),(1,4),(3,4)],g051,111),
    ([(1,2),(1,5),(2,5)],g052,111),
    ([(1,2),(1,5),(2,4)],g053,121),
    ([(1,2),(1,4),(2,5)],g054,121),
    ([(1,2),(1,4),(2,4)],g055,111),
    ([(1,2),(1,3),(2,3)],g056,135),
    ([(2,3),(4,5)],g077,216),
    ([(1,5),(2,3)],g078,224),
    ([(1,4),(2,3)],g079,224),
    ([(1,3),(4,5)],g080,216),
    ([(1,3),(2,5)],g081,224),
    ([(1,3),(2,4)],g082,224),
    ([(1,2),(4,5)],g083,216),
    ([(1,2),(3,5)],g084,224),
    ([(1,2),(3,4)],g085,224)]
theorem check_132_4 : cell l132 rows_132_4 224 22 6 win_132_4 :=
  ⟨⟨⟨of_decide_eq_true rfl,rfl,g044_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g045_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g046_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g047_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g048_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g049_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g050_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g051_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g052_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g053_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g054_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g055_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g056_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g077_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g078_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g079_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g080_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g081_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g082_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g083_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g084_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g085_count⟩,trivial⟩,of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,
    of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,of_decide_eq_true rfl⟩
def rows_132_5 : List (Row 5) :=
  [([(4,5)],g124,324),
    ([(3,5)],g125,336),
    ([(3,4)],g126,336),
    ([(2,5)],g127,336),
    ([(2,4)],g128,336),
    ([(2,3)],g129,360),
    ([(1,5)],g130,336),
    ([(1,4)],g131,336),
    ([(1,3)],g132,360),
    ([(1,2)],g133,360)]
theorem check_132_5 : cell l132 rows_132_5 360 10 3 win_132_5 :=
  ⟨⟨⟨of_decide_eq_true rfl,rfl,g124_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g125_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g126_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g127_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g128_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g129_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g130_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g131_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g132_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g133_count⟩,trivial⟩,of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,
    of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,of_decide_eq_true rfl⟩
def rows_132_6 : List (Row 5) :=
  [([],g186,540)]
theorem check_132_6 : cell l132 rows_132_6 540 1 1 win_132_6 :=
  ⟨⟨⟨of_decide_eq_true rfl,rfl,g186_count⟩,trivial⟩,of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,
    of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,of_decide_eq_true rfl⟩
def rows_1231_4 : List (Row 6) :=
  [([(3,4),(3,5),(4,5)],g148,324),
    ([(2,4),(2,5),(4,5)],g149,288),
    ([(2,3),(2,5),(3,5)],g150,288),
    ([(2,3),(2,4),(3,4)],g151,288),
    ([(1,5),(2,4),(5,6)],g153,281),
    ([(1,5),(2,4),(4,6)],g154,281),
    ([(1,5),(2,4),(4,5)],g155,308),
    ([(1,5),(2,4),(3,6)],g156,288),
    ([(1,5),(2,3),(5,6)],g157,281),
    ([(1,5),(2,3),(4,6)],g158,288),
    ([(1,5),(2,3),(3,6)],g159,281),
    ([(1,5),(2,3),(3,5)],g160,308),
    ([(1,4),(2,5),(5,6)],g161,281),
    ([(1,4),(2,5),(4,6)],g162,281),
    ([(1,4),(2,5),(4,5)],g163,308),
    ([(1,4),(2,5),(3,6)],g164,288),
    ([(1,4),(2,3),(5,6)],g165,288),
    ([(1,4),(2,3),(4,6)],g166,281),
    ([(1,4),(2,3),(3,6)],g167,281),
    ([(1,4),(2,3),(3,4)],g168,308),
    ([(1,4),(1,5),(4,5)],g169,288),
    ([(1,3),(2,5),(5,6)],g170,281),
    ([(1,3),(2,5),(4,6)],g171,288),
    ([(1,3),(2,5),(3,6)],g172,281),
    ([(1,3),(2,5),(3,5)],g173,308),
    ([(1,3),(2,4),(5,6)],g174,288),
    ([(1,3),(2,4),(4,6)],g175,281),
    ([(1,3),(2,4),(3,6)],g176,281),
    ([(1,3),(2,4),(3,4)],g177,308),
    ([(1,3),(1,5),(3,5)],g178,288),
    ([(1,3),(1,4),(3,4)],g179,288),
    ([(2,5),(3,4)],g196,552),
    ([(2,4),(3,5)],g197,552),
    ([(2,3),(4,5)],g198,552),
    ([(1,5),(3,4)],g199,552),
    ([(1,4),(3,5)],g201,552),
    ([(1,3),(4,5)],g202,552),
    ([(1,2),(4,5)],g203,576),
    ([(1,2),(3,5)],g204,576),
    ([(1,2),(3,4)],g205,576)]
theorem check_1231_4 : cell l1231 rows_1231_4 576 40 3 win_1231_4 :=
  ⟨⟨⟨of_decide_eq_true rfl,rfl,g148_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g149_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g150_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g151_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g153_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g154_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g155_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g156_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g157_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g158_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g159_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g160_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g161_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g162_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g163_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g164_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g165_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g166_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g167_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g168_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g169_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g170_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g171_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g172_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g173_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g174_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g175_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g176_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g177_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g178_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g179_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g196_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g197_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g198_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g199_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g201_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g202_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g203_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g204_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g205_count⟩,trivial⟩,of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,
    of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,of_decide_eq_true rfl⟩
def rows_1231_5 : List (Row 6) :=
  [([(4,5)],g242,864),
    ([(3,5)],g243,864),
    ([(3,4)],g244,864),
    ([(2,5)],g245,828),
    ([(2,4)],g246,828),
    ([(2,3)],g247,828),
    ([(1,5)],g248,828),
    ([(1,4)],g249,828),
    ([(1,3)],g250,828),
    ([(1,2)],g251,864)]
theorem check_1231_5 : cell l1231 rows_1231_5 864 10 4 win_1231_5 :=
  ⟨⟨⟨of_decide_eq_true rfl,rfl,g242_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g243_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g244_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g245_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g246_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g247_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g248_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g249_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g250_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g251_count⟩,trivial⟩,of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,
    of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,of_decide_eq_true rfl⟩
def rows_1231_6 : List (Row 6) :=
  [([],g254,1296)]
theorem check_1231_6 : cell l1231 rows_1231_6 1296 1 1 win_1231_6 :=
  ⟨⟨⟨of_decide_eq_true rfl,rfl,g254_count⟩,trivial⟩,of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,
    of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,of_decide_eq_true rfl⟩
def rows_1321_4 : List (Row 6) :=
  [([(2,3),(2,5),(3,5)],g135,288),
    ([(2,3),(2,5),(3,4)],g136,308),
    ([(2,3),(2,4),(3,5)],g137,308),
    ([(2,3),(2,4),(3,4)],g138,288),
    ([(1,3),(1,5),(3,5)],g139,288),
    ([(1,3),(1,5),(3,4)],g140,308),
    ([(1,3),(1,4),(3,5)],g141,308),
    ([(1,3),(1,4),(3,4)],g142,288),
    ([(1,2),(1,5),(2,5)],g143,288),
    ([(1,2),(1,5),(2,4)],g144,308),
    ([(1,2),(1,4),(2,5)],g145,308),
    ([(1,2),(1,4),(2,4)],g146,288),
    ([(1,2),(1,3),(2,3)],g147,324),
    ([(2,3),(4,5)],g187,576),
    ([(1,5),(2,3)],g188,552),
    ([(1,4),(2,3)],g189,552),
    ([(1,3),(4,5)],g190,576),
    ([(1,3),(2,5)],g191,552),
    ([(1,3),(2,4)],g192,552),
    ([(1,2),(4,5)],g193,576),
    ([(1,2),(3,5)],g194,552),
    ([(1,2),(3,4)],g195,552)]
theorem check_1321_4 : cell l1321 rows_1321_4 576 22 3 win_1321_4 :=
  ⟨⟨⟨of_decide_eq_true rfl,rfl,g135_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g136_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g137_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g138_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g139_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g140_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g141_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g142_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g143_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g144_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g145_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g146_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g147_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g187_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g188_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g189_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g190_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g191_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g192_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g193_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g194_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g195_count⟩,trivial⟩,of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,
    of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,of_decide_eq_true rfl⟩
def rows_1321_5 : List (Row 6) :=
  [([(4,5)],g232,864),
    ([(3,5)],g233,828),
    ([(3,4)],g234,828),
    ([(2,5)],g235,828),
    ([(2,4)],g236,828),
    ([(2,3)],g237,864),
    ([(1,5)],g238,828),
    ([(1,4)],g239,828),
    ([(1,3)],g240,864),
    ([(1,2)],g241,864)]
theorem check_1321_5 : cell l1321 rows_1321_5 864 10 4 win_1321_5 :=
  ⟨⟨⟨of_decide_eq_true rfl,rfl,g232_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g233_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g234_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g235_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g236_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g237_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g238_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g239_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g240_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g241_count⟩,trivial⟩,of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,
    of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,of_decide_eq_true rfl⟩
def rows_1321_6 : List (Row 6) :=
  [([],g253,1296)]
theorem check_1321_6 : cell l1321 rows_1321_6 1296 1 1 win_1321_6 :=
  ⟨⟨⟨of_decide_eq_true rfl,rfl,g253_count⟩,trivial⟩,of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,
    of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,of_decide_eq_true rfl⟩
def rows_1222_4 : List (Row 6) :=
  [([(2,4),(5,6)],g096,136),
    ([(2,4),(4,6)],g097,144),
    ([(2,4),(4,5)],g098,144),
    ([(2,4),(3,6)],g099,144),
    ([(2,4),(3,5)],g100,144),
    ([(2,3),(5,6)],g101,136),
    ([(2,3),(4,6)],g102,144),
    ([(2,3),(4,5)],g103,144),
    ([(2,3),(3,6)],g104,144),
    ([(2,3),(3,5)],g105,144),
    ([(1,4),(5,6)],g106,136),
    ([(1,4),(4,6)],g107,144),
    ([(1,4),(4,5)],g108,144),
    ([(1,4),(3,6)],g109,144),
    ([(1,4),(3,5)],g110,144),
    ([(1,3),(5,6)],g111,136),
    ([(1,3),(4,6)],g112,144),
    ([(1,3),(4,5)],g113,144),
    ([(1,3),(3,6)],g114,144),
    ([(1,3),(3,5)],g115,144),
    ([(1,2),(5,6)],g116,144),
    ([(1,2),(4,6)],g117,156),
    ([(1,2),(4,5)],g118,156),
    ([(1,2),(3,6)],g119,156),
    ([(1,2),(3,5)],g120,156),
    ([(3,4)],g152,320)]
theorem check_1222_4 : cell l1222 rows_1222_4 320 26 1 win_1222_4 :=
  ⟨⟨⟨of_decide_eq_true rfl,rfl,g096_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g097_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g098_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g099_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g100_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g101_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g102_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g103_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g104_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g105_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g106_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g107_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g108_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g109_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g110_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g111_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g112_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g113_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g114_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g115_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g116_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g117_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g118_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g119_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g120_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g152_count⟩,trivial⟩,of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,
    of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,of_decide_eq_true rfl⟩
def rows_1222_5 : List (Row 6) :=
  [([],g200,480)]
theorem check_1222_5 : cell l1222 rows_1222_5 480 1 1 win_1222_5 :=
  ⟨⟨⟨of_decide_eq_true rfl,rfl,g200_count⟩,trivial⟩,of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,
    of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,of_decide_eq_true rfl⟩
def rows_1222_6 : List (Row 6) :=
  [([],g200,480)]
theorem check_1222_6 : cell l1222 rows_1222_6 480 1 1 win_1222_5 :=
  ⟨⟨⟨of_decide_eq_true rfl,rfl,g200_count⟩,trivial⟩,of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,
    of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,of_decide_eq_true rfl⟩
def rows_12221_4 : List (Row 7) :=
  [([(2,4),(5,6)],g206,408),
    ([(2,4),(4,6)],g207,377),
    ([(2,4),(4,5)],g208,377),
    ([(2,4),(3,6)],g209,377),
    ([(2,4),(3,5)],g210,377),
    ([(2,3),(5,6)],g211,408),
    ([(2,3),(4,6)],g212,377),
    ([(2,3),(4,5)],g213,377),
    ([(2,3),(3,6)],g214,377),
    ([(2,3),(3,5)],g215,377),
    ([(1,4),(5,6)],g216,408),
    ([(1,4),(4,6)],g217,377),
    ([(1,4),(4,5)],g218,377),
    ([(1,4),(3,6)],g219,377),
    ([(1,4),(3,5)],g220,377),
    ([(1,3),(5,6)],g221,408),
    ([(1,3),(4,6)],g222,377),
    ([(1,3),(4,5)],g223,377),
    ([(1,3),(3,6)],g224,377),
    ([(1,3),(3,5)],g225,377),
    ([(1,2),(5,6)],g226,432),
    ([(1,2),(4,6)],g227,408),
    ([(1,2),(4,5)],g228,408),
    ([(1,2),(3,6)],g229,408),
    ([(1,2),(3,5)],g230,408),
    ([(3,4)],g252,800)]
theorem check_12221_4 : cell l12221 rows_12221_4 800 26 1 win_12221_4 :=
  ⟨⟨⟨of_decide_eq_true rfl,rfl,g206_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g207_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g208_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g209_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g210_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g211_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g212_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g213_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g214_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g215_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g216_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g217_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g218_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g219_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g220_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g221_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g222_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g223_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g224_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g225_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g226_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g227_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g228_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g229_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g230_count⟩,
    ⟨of_decide_eq_true rfl,rfl,g252_count⟩,trivial⟩,of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,
    of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,of_decide_eq_true rfl⟩
def rows_12221_5 : List (Row 7) :=
  [([],g255,1200)]
theorem check_12221_5 : cell l12221 rows_12221_5 1200 1 1 win_12221_5 :=
  ⟨⟨⟨of_decide_eq_true rfl,rfl,g255_count⟩,trivial⟩,of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,
    of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,of_decide_eq_true rfl⟩
def rows_12221_6 : List (Row 7) :=
  [([],g255,1200)]
theorem check_12221_6 : cell l12221 rows_12221_6 1200 1 1 win_12221_5 :=
  ⟨⟨⟨of_decide_eq_true rfl,rfl,g255_count⟩,trivial⟩,of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,
    of_decide_eq_true rfl,of_decide_eq_true rfl,rfl,of_decide_eq_true rfl⟩
end Trees32
