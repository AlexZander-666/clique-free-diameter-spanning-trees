# Count25 — 有限规则与超额三的全部取等图

由 Bowen Zuo 提供思路、决策和方法，AI 负责撰写代码等工作。

这是题号 25 的证明源包。入口 Count25.lean 导入 Count25.Answer。Count25.question25 的陈述是 ExactRule，Count25.question25_three 给出超额三的值及所有无根取等图。单段端点是标记，最终的图同构不要求保标记。各图的树数指整点集上的 SimpleGraph.IsTree 子图数。主声明不要求饱和，亦不要求原图末层单点。Graph、Net、Layout、Rule 和 Explicit 展开所用定义。Classify.Solution 的十条实例在 Tables.lean。

Lean 源码本身不读任何外部数表或证书文件。Local/C00 至 C15 中 256 项都是要由内核重新计算的等式。Local/B 开头的 14 个模块用禁团缺边分支和前驱证明上界，覆盖未饱和子图，且给出等号必要条件。Win 和 Realize 证明反向。Explicit 将获胜边表逐项与满带减去指定边的定义比对。Layout.fixed_iff 在固定零／正间隔型中给出一组见证，完整长度由 Rule.Member 给出。每个码用 w+1 个非负整数，超过实际段数加一的尾坐标无影响，可置零。Unrooted.answers 与 rejects 是无根判等及逐个双射失败的有限证书。Lean 证明采用有限集及经典选择刻画搜索与最大值，附带的 Python 实现是另行核验的同一数学方法。

## 离线重建

使用 Python 3.11 以上、git 和锁定的 Lean 4.33.1，令 PATH 以该工具链的 bin 开头。准备一层只读依赖目录，其中 mathlib、batteries 等九个子目录是 lake-manifest.json 对应的 Git 检出，项目导入需要的依赖已在各自的 .lake/build/lib/lean 下编译。设置 COUNT25_DEPS 为这个目录的绝对路径，解包后在本目录用一个不存在的输出目录执行

    python3 -IB cold.py ../verify "$COUNT25_DEPS" all

程序逐项比对提交和跟踪文件，显式限定导入路径，串行以 lean -j1 从源码构建全部本项目目标，用展开后的原题检查 validation/Contract.lean，导出全部具名声明的类型和公理，并核对 validation/types.txt。另须通过独立的常数与漏图负测及恢复正常样本。leanchecker -v 按单一模块逐个重放，不运行无目标的全路径扫描。查询编译器和依赖、命令退出码和耗时、实际 stdout/stderr 见输出目录。也可先以 build 模式仅重建，再用同一输出目录及 replay 模式重放。fresh 为可选的附加单入口重放，导入闭包较大。

依赖提交固定。项目冷建不等于从源码重编 Mathlib。Lambda 绑定、点类型和公理以实测报告为准。原件 validation/types.txt 用 #check @ 和逐项 #print axioms 导出 1,236 个显式具名声明，另列出定义原文；不把编译器自动生成的每个辅助声明另作具名项。允许的基础公理为 propext、Classical.choice、Quot.sound。输出按字节比较对工具版本敏感。所有旧输出只用于对比，不能充当证明。
