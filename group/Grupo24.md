# Agrupación de la suma y cálculo de las doce capas

Para la rama $b$, la marca $s$, la celda $z$ y la capa $u$ de profundidad vertical cero, sean $e,f$ los indicadores de coincidencia de rama y fila, $k$ el número de coincidencias de columna y bloque, y $a$ la masa de la celda en $\{35,77,119,154\}$. El índice utilizado por el cálculo es

$$
 t=8(\lfloor a/35\rfloor-1)+4f+e+k,\qquad 0\le t<32.
$$

Con $U=u+1$ se recupera la carga como $1+(t\bmod4)+(\lfloor t/4\rfloor\bmod2)U$. El valor $a$ se recupera de $\lfloor t/8\rfloor$. Estos índices permiten agrupar **solo la suma inicial**. El máximo del incremento usa los tipos de la revisión 23, que además incluyen el peso.

En cada una de las 32 clases se acumulan los pesos de todas las celdas, conservando sus multiplicidades. Denotemos estos acumulados por $A_t$. Para una tarifa $i$ y un nivel $u$, el valor antes de añadir el incremento es

$$
  c_u\sum_{t=0}^{31} A_t P_i(a_t,n_t(u)),
  \qquad (c_0,c_1,c_2,\ldots,c_{11})=(1,4,2,\ldots,2).
$$

Los $A_t$ son los mismos para los 39 precios de continuación. Para $u>0$ tampoco varían con $u$. En la esquina se incluye en $A_t$ el factor horizontal 1 o 4, que depende de la celda. La prueba de la identidad agrupa la suma en fibras finitas sobre los 32 índices. La prueba del incremento usa la lista reducida del módulo EnvelopeBridge23.

## Qué expresan los lemas

- **coef24_linear** demuestra la identidad para cualquier función de los 32 tipos.
- **value32** y **candidate32** reescriben la suma original y el candidato completo con los precios empaquetados de la revisión 21.
- **key32_formula** enlaza el índice con los indicadores reales de la cuadrícula y la división entera de la masa por 35.
- **layer32** y **twelve32** dan la igualdad para los máximos sobre cualquier conjunto finito de marcas por capa. Se redondea antes de sumar. La cancelación del factor 2 en la capa $u=1$ está incluida.
- **independent_scaled24** y **coupled_scaled24** dan las sustituciones para precios que satisfacen las igualdades indicadas en **laneAssumptions24**. Corresponden a las formas de las conclusiones de **scaled_eq** y **price_eq** del proyecto. En la segunda sustitución, la marca primaria se mantiene fija en la suma completa, y las 96 capas con $v>0$ se representan mediante una función arbitraria de dicha marca.

Para precisar el último punto, el numerador de la contribución con $v=0$ y marca $s$ es el candidato en $s$ más $u$ veces el máximo de ese candidato al cambiar únicamente la fila de $s$. Se divide por $(1+u)$ y el denominador de masa en una sola operación de techo. El máximo sobre las marcas primarias se toma después de añadir las capas de profundidad vertical positiva.

## Alcance y reproducción

El control aislado utiliza las definiciones geométricas extraídas por el programa de la revisión 23 y las tarifas originales de PriceData21. Se vuelve a verificar la tabla de dominancias. Para reducir dependencias, WideReduced24 contiene únicamente los lemas necesarios sobre los campos de 128 bits y los prueba en Lean con Init. En la copia de EnvelopeBridge23 se importa la geometría aislada y se especifica Nat.zero_mul en la prueba de load_eq. Los archivos del proyecto se conservan intactos.

Con Lean 4.28.0 y Mathlib disponibles en el entorno del proyecto, desde la carpeta de este suplemento se puede ejecutar

~~~sh
bash check_group24.sh
~~~

El script trabaja en una carpeta temporal y usa los archivos de la subcarpeta aislada. Para regenerarlos desde la revisión e5b4087 del proyecto y exigir que coincidan con las copias adjuntas, se puede pasar como primer argumento la raíz del repositorio. El segundo control con LeanChecker se activa con REPLAY=1. Los tres módulos que se pueden incorporar a una compilación completa son GroupBase24, GroupRound24 y GroupJoint24. En ese caso se usan las importaciones del proyecto y se omite el sustituto aislado WideReduced24.

Estas identidades justifican transformaciones del cálculo. Para certificar las desigualdades geométricas de **Initial23** hace falta identificar los parámetros con los perfiles y conjuntos de marcas del proyecto, y probar que los resultados concretos de los máximos son los utilizados al comparar con los presupuestos.
