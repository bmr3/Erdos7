# Residuos privados de un módulo obligatorio

Sea \(x\) obligatorio en el sentido de que toda cobertura impar con módulos distintos mayores que uno y de rango a lo sumo nueve usa el módulo \(x\). Fijemos una de estas coberturas y su periodo \(Q\). Escribamos \(r_x\) para el número de residuos módulo \(Q\) que sólo cubre la clase de módulo \(x\).

**Proposición.** Si \(p\mid Q\) es primo, \(D\mid Q\) y \(p\nmid D\), entonces
\[
(p-1)r_x\ge \tau(D),
\]
donde \(\tau\) cuenta los divisores positivos. En particular, si \(d\mid x\) es otro módulo de la familia entonces \(a_x\not\equiv a_d\pmod d\). En esta última conclusión basta que \(x\) sea obligatorio.

**Prueba.** Escribamos \(Q=AB\), con \(A=p^{v_p(Q)}\). Entonces \(D\mid B\). Al retirar la clase de módulo \(x\) quedan \(r_x\) clases residuales descubiertas módulo \(Q\). Más generalmente, consideremos cualquier familia de módulos distintos mayores que uno que dividan \(AB\), con \(x\mid AB\) ausente y con los huecos contenidos en \(n\) clases módulo \(AB\).

Si \(n=0\) hay una cobertura que omite \(x\), imposible por obligatoriedad. Si \(n>0\), pasamos al periodo \(ApB\). Las \(n\) clases se desdoblan en \(np\) clases. Tenemos disponibles los \(\tau(B)\) módulos distintos \(Apd\) con \(d\mid B\). Ninguno divide a \(AB\), de modo que son nuevos y diferentes de \(x\). Cada uno puede cubrir por completo una clase elegida módulo \(ApB\), pues divide al nuevo periodo. Tras asignar un módulo diferente a cada clase que podamos retirar, quedan a lo sumo
\[
n'=\max\{0,np-\tau(B)\}.
\]
El periodo sigue siendo impar y conserva su conjunto de primos. Si \(n(p-1)<\tau(B)\) entonces \(n'<n\). Sustituimos \(A\) por \(Ap\) y repetimos. El descenso tiene que acabar en cero, lo que contradice la obligatoriedad de \(x\). Así \((p-1)r_x\ge\tau(B)\ge\tau(D)\). La incongruencia se deduce de que la clase módulo \(d\) no puede contener la clase obligatoria.

**Aplicación condicional.** Si \(6557114959770375\mid Q\), podemos tomar \(p=3\) y \(D=5^3 7^2 11^2 13^2\cdot17\cdot19\cdot23\cdot29=26984012180125\), con \(\tau(D)=1728\). Resultan al menos **864 residuos privados por cada módulo obligatorio**. Bajo la hipótesis adicional de obligatoriedad de los 27 módulos de la lista de Columns11, hay al menos **23 328** residuos privados distintos en total, pues son disjuntos para módulos diferentes. Estas cotas por sí solas no excluyen una cobertura de rango nueve.

## Verificación

Tras los módulos anteriores, el orden de compilación es Private12, Pressure12, Multiplicity12 y Combined12. La proposición está en OddCoverPrivate.private_divisors, y las aplicaciones condicionales en private_864 y private_23328. Las hipótesis de obligatoriedad y divisibilidad son explícitas. El argumento por descenso no requiere certificar las estimaciones de distorsión.
