# Brownian SIR：Dauvergne–Sly 封装的 Lean 证明

本包替换外部接口中原有的 Dauvergne–Sly 公理。不修改公开定理的名字或陈述：
```lean
theorem SIR.dauvergne_sly_encapsulation (d : ℕ) (hd : 2 ≤ d) :
    Nonempty (SIR.ExternalEncapsulation d)
```

- **入口**：`src/External.lean`；保留原种子场、时钟、封装事件、分量有限性和随机支配接口。LSS 的已核验实现继续可用。
- **验证**：固定工具链和 Mathlib 版本见根目录。运行 `./VERIFY.sh`。依赖未准备时，先在可联网环境用 `lake exe cache get` 获取对应缓存。审计同时检查原声明、事件概率下界以及可供下游调用的具体封装接口。
- **证明结构**：先证明稀疏种子的概率分支；再建立实际环带尺度上的红方绕行上界和压缩蓝路径下界；最后用首个新种子的真实到达时间赢得局部门槛竞争，并在实际连通域上把各层组合起来。随机支配通过原有单调耦合投影得到。
- **范围**：外部封装与 LSS 模块源码和日志，无编译缓存。这不是对整个 Brownian SIR 总定理或其余子模块的验收。
- **文献**：[Dauvergne–Sly 的 SIR 论文，§3](https://arxiv.org/pdf/2209.06037)；[竞争生长封装及多尺度证明，Theorem 2.1 和 §§2.3–2.5](https://arxiv.org/pdf/2105.11947)。
